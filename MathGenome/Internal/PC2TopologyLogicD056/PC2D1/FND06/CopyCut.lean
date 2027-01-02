import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
universe u v t w z
namespace PC2D1.FND06.CopyCut
noncomputable section

theorem restriction : restrictionExpected.{u,v,t,w,z} := by
  intro M Q N B C E F R S H K β V L A ρ δ c d j h hc hj hd hh
  let D := fun x y => ∃ (f : Fn B) (g : Fn C) (a : B.Lg),
    x = name E ρ (f,a) ∧ y = name F δ (g,S.l a) ∧
    ∀ i, R (value f i) (value g (S.k i))
  have total (x) : ∃ y, D x y := by
    obtain ⟨_,⟨f,a⟩,rfl⟩ := x
    obtain ⟨g,hg⟩ := A.1 f.val
    let G : Fn C := ⟨g,S.common.graph hg S.cut f.property⟩
    refine ⟨_,f,G,a,rfl,rfl,fun i => ?_⟩
    obtain ⟨_,_,u,v,t⟩ := S.common.val hg (readVal f i)
    rw [(S.common.eq u (S.coord i)).mp rfl] at t
    rwa [← (G.property.1.2 _ (C.identify (S.k i)).property).unique t (readVal G _)]
  have range (y) : edge F δ y (h V) ↔ ∃ x, D x y := by
    let b : B.Lg := ⟨B.κ,B.lt⟩
    rw [hh V (S.l b)]
    constructor
    · intro hy
      obtain ⟨g,a,rfl,wg⟩ := boundedName K δ d hd hy (V := V)
        (by intro i; rw [hd]; exact fun _ p => p)
      have rev (i) : flip R (ground (B := C) i) (ground (B := B) (S.k.symm i)) := by
        simpa only [flip,Equiv.apply_symm_apply] using S.coord (S.k.symm i)
      obtain ⟨f,u⟩ := fromGraphs (B := C) (C := B) S.common.rev S.k.symm S.cut rev
        (fun g wg => (A.2 _).mp (L.bound K g wg)) g wg
      obtain ⟨a,rfl⟩ := S.l.surjective a
      refine ⟨_,f,g,a,rfl,rfl,fun i => ?_⟩
      simpa only [flip,Equiv.symm_apply_apply] using u (S.k i)
    · rintro ⟨_,f,g,a,rfl,rfl,u⟩
      rw [member K,memIff K]
      apply (bigTrue F).mono
      intro w _
      change C.s (value g (w (S.l a))) (value (d V) (w (S.l b)))
      rw [hd]
      obtain ⟨i,e⟩ := S.k.surjective (w (S.l a))
      rw [← e]
      exact (A.2 _).mpr ⟨_,u i⟩
  refine ⟨D,?_,⟨total,range⟩,?_,fun f g u a => ⟨f,g,a,rfl,rfl,u⟩⟩
  · constructor
    · rintro _ _ _ _ ⟨f,g,a,rfl,rfl,u⟩ ⟨m,n,b,rfl,rfl,v⟩
      rw [same H,same K]
      exact atoms S H K Eq Eq (Core.eq 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        S.common.eq u v a b
    · rintro _ _ _ _ ⟨f,g,a,rfl,rfl,u⟩ ⟨m,n,b,rfl,rfl,v⟩
      rw [member H,member K]
      exact atoms S H K B.s C.s (Core.mem 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        S.common.mem u v a b
    · exact fun _ a _ => total a
    · rintro _ _ ⟨f,g,a,rfl,rfl,u⟩ y hy
      obtain ⟨m,b,rfl,p⟩ := boundedName K δ d hd hy (V := V) (by
        intro i
        obtain ⟨i,rfl⟩ := S.k.surjective i
        exact fun x hx => (A.2 x).mpr (S.common.right (u i) x hx))
      apply (range _).mp
      rw [hh V b,member K,memIff K]
      apply (bigTrue F).mono
      intro w _
      change C.s (value m (w b)) (value (d V) (w b))
      rw [hd]
      exact p _
  · intro x y r
    let a : B.Lg := ⟨B.κ,B.lt⟩
    refine ⟨c x,d y,a,hj _ _,hh _ _,fun i => ?_⟩
    rw [hc,hd]
    exact r

section
variable {Q : Type v} [Nonempty Q] {n : ℕ}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
open ChangeBase.OrdCode

private def scheme (p : BinaryForm (Fin n)) : Form (Option (Fin n)) :=
  let q := Formula.relabel (Option.map (Option.map some)) p
  let t := Formula.relabel (Option.map (Option.map (fun j => some (some j)))) p
  (Core.ball v0 (Core.exist q)).imp
    (Core.exist (Core.ball v1 (Core.exist (Core.mem v0 v2 ⊓ t))) ⊓
     Core.exist (Core.functionGraph v0 v1 ⊓
       Core.ball v1 (Core.exist (Core.eval v2 v1 v0 ⊓ t))))

private theorem fnReal (r : Q → Q → Prop) {α : Type} (x y : α) (s : α → Q) :
    @Formula.Realize L Q (Core.interpret r) α (Core.functionGraph x y) s ↔
      Core.graphOn r (s x) (s y) := (graphFormulas r s x y x).2.2.1

private theorem schemeReal (r : Q → Q → Prop) (p : BinaryForm (Fin n))
    (v : Fin n → Q) (a : Q) :
    Core.truth r (scheme p) (fun i => i.elim a v) ↔
      SetTheory.collectsAt r p v a ∧ SetTheory.choosesAt r p v a := by
  let _ := Core.interpret r
  simp only [Core.truth,scheme,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,fnReal,evalReal,memR,Formula.realize_relabel,Option.elim_some,Option.elim_none]
  rw [imp_and]
  unfold SetTheory.collectsAt SetTheory.choosesAt Core.satisfies
  have e (x y : Q) :
      (fun i : Option (Option (Option (Fin n))) => i.elim y
        (fun j => j.elim x (fun l => l.elim a v))) ∘ Option.map (Option.map some) =
      fun i : Option (Option (Fin n)) => i.elim y (fun j => j.elim x v) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  have f (b x y : Q) :
      (fun i : Option (Option (Option (Option (Fin n)))) => i.elim y
        (fun j => j.elim x (fun l => l.elim b (fun k => k.elim a v)))) ∘
        Option.map (Option.map (fun j => some (some j))) =
      fun i : Option (Option (Fin n)) => i.elim y (fun j => j.elim x v) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  simp only [e,f]

theorem reflectInstances : reflectExpected.{v,t} := by
  intro Q N _ _ r s i hi a I n p v
  apply (schemeReal r p v a).mp
  apply (ChangeBase.elementaryFinite hi _ _).mpr
  have e : i ∘ (fun j : Option (Fin n) => j.elim a v) =
      fun j => j.elim (i a) (i ∘ v) := by funext j; cases j <;> rfl
  rw [e]
  exact (schemeReal s p _ _).mpr (I n p _)
end

theorem regular : regularExpected.{u,v} := by
  intro M Q B H β V L tr
  let _ := Core.interpret B.s
  let U := Below B.s V
  let a : U := ⟨B.cut,L.ordinals _ L.above⟩
  let : Nonempty U := ⟨a⟩
  let r := fun x y : U => B.s x.val y.val
  have trans : Trans B.s V := by
    intro x hx y hy
    obtain ⟨i,hi⟩ := (L.cover x).mp hx
    exact (L.cover y).mpr ⟨i,tr i x hi y hy⟩
  let D : Diagram r B.s (fun x y => x.val = y) := by
    constructor
    · rintro x _ y _ rfl rfl
      exact Subtype.ext_iff
    · rintro x _ y _ rfl rfl
      rfl
    · exact fun _ x _ => ⟨_,rfl⟩
    · rintro x _ rfl y hy
      exact ⟨⟨y,trans _ x.property y hy⟩,rfl⟩
  let idx (i : B.K) : U := ⟨ground i,trans _ a.property _ (B.identify i).property⟩
  change Instances r a
  intro n p s
  let R := fun x y : U => Core.truth r p (fun j => j.elim y (fun k => k.elim x s))
  have build (tot : ∀ x, r x a → ∃ y, R x y) :
      ∃ b f, Core.graphOn r f a ∧ ∀ x, r x a →
        ∃ y, r y b ∧ Core.graphValue r f x y ∧ R x y := by
    let J := Fin 1 ⊕ Option (Fin n)
    let slot : Option (Option (Fin n)) → Option J
      | none => none
      | some none => some (.inl 0)
      | some (some i) => some (.inr (some i))
    let guard : Form (Option (Option J)) := Core.mem none (some (some (.inr none)))
    let q : Form (Option J) := Core.mem none (some (.inr none)) ⊓ Core.translate guard slot p
    let v := fun j : Option (Fin n) => j.elim V (Subtype.val ∘ s)
    let env := fun (t : Fin 1 → B.K) (y : Q) (j : Option J) =>
      j.elim y (Sum.elim (ground ∘ t) v)
    have test (t : Fin 1 → B.K) (y : U) :
        Core.truth B.s (Core.translate guard slot p) (env t y.val) ↔ R (idx (t 0)) y := by
      symm
      exact interpretation B.s {x | B.s x V} guard slot p
        (fun j => j.elim y (fun k => k.elim (idx (t 0)) s)) (env t y.val)
        (by intro i; rcases i with _|(_|_) <;> rfl) (fun _ => Iff.rfl)
    obtain ⟨_,g,hg,h⟩ := H.select (n := 0) q v (by
      intro t
      obtain ⟨y,hy⟩ := tot (idx (t 0)) (B.identify _).property
      exact ⟨y.val,Formula.realize_inf.mpr ⟨y.property,(test t y).mpr hy⟩⟩)
    let G : Fn B := ⟨g,hg⟩
    have witness (i : B.K) : ∃ y : U, value G i = y.val ∧ R (idx i) y := by
      obtain ⟨y,_,hy,hr⟩ := h (fun _ => i)
      have m : B.s y V ∧ Core.truth B.s (Core.translate guard slot p)
          (env (fun _ => i) y) := Formula.realize_inf.mp hr
      exact ⟨⟨y,m.1⟩,(hg.1.2 _ (B.identify i).property).unique (readVal G i) hy,
        (test _ ⟨y,m.1⟩).mp m.2⟩
    have gv := L.bound H G (by
      intro i
      obtain ⟨y,e,_⟩ := witness i
      rw [e]
      exact y.property)
    obtain ⟨j,hj⟩ := (L.cover _).mp gv
    obtain ⟨k,hk⟩ := L.power j
    let b : U := ⟨L.stage j,(L.cover _).mpr ⟨k,hk _ (fun _ z => z)⟩⟩
    let f : U := ⟨g,gv⟩
    refine ⟨b,f,D.rev.graph (f := g) (g := f) (x := B.cut) (y := a) rfl rfl hg,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := B.identify.surjective ⟨x.val,hx⟩
    have e : idx i = x := Subtype.ext (congrArg (fun z : Below B.s B.cut => z.val) hi)
    subst x
    obtain ⟨y,ey,hy⟩ := witness i
    have val := readVal G i
    rw [ey] at val
    obtain ⟨x',y',hx',hy',m⟩ := D.rev.val (x := ground i) (y := y.val)
      (g := f) (f := g) rfl val
    have u : x' = idx i := Subtype.ext hx'
    have w : y' = y := Subtype.ext hy'
    rw [u,w] at m
    refine ⟨y,?_,m,hy⟩
    obtain ⟨z,hz,_,_,l,hl,o⟩ := val
    exact tr j l (tr j z (tr j g hj z hz) l ((o l).mpr (.inr rfl))) y.val
      ((hl y.val).mpr (.inr rfl))
  constructor
  · intro tot
    obtain ⟨b,_,_,h⟩ := build tot
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨y,m,_,e⟩ := h x hx
    exact ⟨y,m,e⟩
  · intro tot
    obtain ⟨_,f,hf,h⟩ := build tot
    refine ⟨f,hf,fun x hx => ?_⟩
    obtain ⟨y,_,m,e⟩ := h x hx
    exact ⟨y,m,e⟩

theorem small : smallExpected.{u,v,t,w,z} := by
  intro M Q N B C E F R S H K V W T U A ρ δ c d j h hc hj hd hh
  let b : B.Lg := ⟨B.κ,B.lt⟩
  have rep (x) (hx : edge E ρ x (j (V 1))) :
      ∃ f : Fn B, ∃ a, x = name E ρ (f,a) ∧ Within f (V 1) := by
    rw [hj _ b] at hx
    exact boundedName H ρ c hc hx (by intro i; rw [hc]; exact fun _ p => p)
  constructor
  · choose f a e using fun x : Below (edge E ρ) (j (V 1)) => rep x.val x.property
    refine ⟨fun x => (fun i => ⟨value (f x) i,(e x).2 i⟩,a x),?_⟩
    intro x y he
    have ha : a x = a y := congrArg Prod.snd he
    have hf (i) : value (f x) i = value (f y) i :=
      congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
    apply Subtype.ext
    rw [(e x).1,(e y).1,ha,same H,eqIff H]
    exact (bigTrue E).mono fun w _ => hf (w (a y))
  obtain ⟨D,diag,m,_,obj,pair⟩ :=
    (compareRanks S H K ρ δ c d j h hc hj hd hh).2.1 V W T U A 1
  have cut := T.power 0 _ T.start
  refine ⟨D,diag,m,obj _ _ S.cut cut,?_,?_⟩
  · rw [hj _ b,hj (V 1) b,member H,memIff H]
    apply (bigTrue E).mono
    intro w _
    change B.s (value (c B.cut) (w b)) (value (c (V 1)) (w b))
    rwa [hc,hc]
  intro x hx
  obtain ⟨f,a,rfl,hf⟩ := rep x hx
  obtain ⟨g,hg⟩ := S.common.left (A (1+3)).related _ (T.bound 1 f hf)
  let G : Fn C := ⟨g,S.common.graph hg S.cut f.property⟩
  have rel (i) : R (value f i) (value G (S.k i)) := by
    obtain ⟨_,_,u,v,t⟩ := S.common.val hg (readVal f i)
    rw [(S.common.eq u (S.coord i)).mp rfl] at t
    rwa [← (G.property.1.2 _ (C.identify (S.k i)).property).unique t (readVal G _)]
  refine ⟨f,G,a,hf,?_,hg,rfl,pair f G hf rel a⟩
  intro i
  obtain ⟨i,rfl⟩ := S.k.surjective i
  exact (S.common.mem (rel i) (A 1).related).mp (hf i)

end
section
open ChangeBase.OrdCode
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up2" x:max => some (some x)
local notation "up4" x:max => some (some (some (some x)))

private def calculation : TupleForm 3 :=
  Core.ball 0 (Core.univ ((Core.eval (up2 2) v1 v0).imp
    (Core.univ ((Core.mem v0 v1).iff
      (Core.exist (Core.mem v0 (up4 0) ⊓
        (Core.eval (up4 1) v0 v3 ⊓ Core.eval (up4 2) v0 v1)))))))

private theorem calculationReal {M : Type u} [Nonempty M] (r : M → M → Prop)
    (v : Fin 3 → M) :
    Core.truth r calculation v ↔
      ∀ x, r x (v 0) → ∀ y, Core.graphValue r (v 2) x y →
        ∀ z, r z y ↔ ∃ p, r p (v 0) ∧ Core.graphValue r (v 1) p x ∧
          Core.graphValue r (v 2) p z := by
  let _ := Core.interpret r
  simp only [Core.truth,calculation,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,memR,Option.elim]

theorem transport : transportExpected.{u,t} := by
  intro M N _ _ r s σ el ext A e g H
  let v := ![A,e,g]
  have move : Computes s (σ A) (σ e) (σ g) :=
    ⟨(graphFormulas s (σ ∘ v) 2 0 0).2.2.1.mp
      ((el (Core.functionGraph 2 0) v).mp ((graphFormulas r v 2 0 0).2.2.1.mpr H.1)),
     (calculationReal s (σ ∘ v)).mp ((el calculation v).mp
       ((calculationReal r v).mpr H.2))⟩
  refine ⟨move,?_⟩
  intro d hd x _ y hxy h acc
  have aux (q : Below s (σ A))
      (aq : Acc (fun a b : Below s (σ A) => Core.graphValue s (σ e) a.val b.val) q) :
      ∀ w, Core.graphValue s (σ g) q.val w → d q = w := by
    induction aq with
    | intro q _ ih =>
      intro w hw
      apply ext
      intro z
      rw [hd,move.2 _ q.property w hw]
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨l,hl⟩ := (move.1.1.2 _ p.property).exists
        exact ⟨_,p.property,hp,(ih p hp l hl).symm ▸ hl⟩
      · rintro ⟨p,hp,a,b⟩
        exact ⟨⟨p,hp⟩,a,ih ⟨p,hp⟩ a z b⟩
  let u := ![g,x,y]
  exact aux _ acc _ ((graphFormulas s (σ ∘ u) 0 1 2).2.1.mp
    ((el (Core.eval 0 1 2) u).mp ((graphFormulas r u 0 1 2).2.1.mpr hxy)))
end

section
open Core Core.Recursion
open private imageRule imageSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
open private restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem recursion : recursionExpected.{u} := by
  intro M _ r H A e wf
  have Z : modelsZF r := H
  let v : Fin 0 → M := Fin.elim0
  have total : totalRule r (imageRule 0) v A e := by
    intro x _ _ _ g _
    obtain ⟨y,hy,un⟩ := existsRange r Z g
    exact ⟨y,(imageSpec v x g y).mpr hy,fun z hz => un z ((imageSpec v x g z).mp hz)⟩
  obtain ⟨f,sol,_⟩ := (closureAndSetRecursion r Z).2 _ v A e wf total
  have hf := sol.2.1
  refine ⟨f,hf,?_⟩
  intro x hx y hy z
  obtain ⟨b,hb,g,hg,w,hw,rule⟩ := sol.2.2 x hx
  have h := restrOn Z hf (fun i hi => ((hb i).mp hi).1) hg
  rw [(hf.1.2 x hx).unique hy hw, (imageSpec v x g w |>.mp rule) z]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,b'⟩ := (hb i).mp ((h.1.1 i).mpr ⟨z,hi⟩)
    exact ⟨i,a,b',valSub (fun t ht => ((hg t).mp ht).1) hi⟩
  · rintro ⟨i,a,b',p,hp,hq⟩
    exact ⟨i,p,(hg p).mpr ⟨hp,i,(hb i).mpr ⟨a,b'⟩,z,hq⟩,hq⟩

private def existence : TupleForm 2 :=
  Core.exist (Core.functionGraph none (some 0) ⊓
    Formula.relabel ![some 0,some 1,none] calculation)

private theorem existenceReal {M : Type u} [Nonempty M] (r : M → M → Prop) (v : Fin 2 → M) :
    Core.truth r existence v ↔ ∃ g, Computes r (v 0) (v 1) g := by
  let _ := Core.interpret r
  unfold Core.truth existence
  rw [existClause]
  apply exists_congr
  intro g
  rw [Formula.realize_inf,Formula.realize_relabel,fnReal]
  exact and_congr Iff.rfl (calculationReal r _)

theorem reflectsCalculation : reflectsCalculationExpected.{u,t} := by
  intro M N _ _ r s σ el A e
  exact (existenceReal r ![A,e]).symm.trans
    ((el existence ![A,e]).trans (existenceReal s (σ ∘ ![A,e])))
end

section
open Core Reflection ExtenderTruth.Codes

theorem boundedRaw : boundedRawExpected.{u} := by
  intro M _ B U Z₀ E g G V
  have Z : modelsZF B.r := Z₀
  obtain ⟨F,hF⟩ := (existsMaps _ Z B.κ V).exists
  obtain ⟨A,hA⟩ := (existsProduct _ Z F B.support).exists
  have domain (p) : B.r p A ↔ ∃ x : Rep B, pairCode x p ∧ Within x.1 V := by
    rw [hA]
    constructor
    · rintro ⟨f,hf,a,ha,hp⟩
      obtain ⟨t,u⟩ := (hF f).mp hf
      let k : Fn B := ⟨f,(Codes.fnReal U f).mp t⟩
      refine ⟨(k,⟨a,ha⟩),hp,?_⟩
      intro i
      obtain ⟨z,hz,m⟩ := (valReal U k i _).mpr rfl
      obtain ⟨x,_,y,hy,n⟩ := u z hz
      have eq := ((pairEquality _ Z _ _ _ _ _ _ m n).mp rfl).2
      change B.s (value k i) V
      rw [U.rel,eq]
      exact hy
    · rintro ⟨⟨k,a⟩,hp,w⟩
      have t := (Codes.fnReal U _).mpr k.property
      refine ⟨k.val,(hF _).mpr ⟨t,?_⟩,a.val,a.property,hp⟩
      intro z hz
      obtain ⟨x,hx,y,hy⟩ := t.2 z hz
      refine ⟨x,hx,y,?_,hy⟩
      have hw : B.s (value k ⟨x,hx⟩) V := w _
      rwa [U.rel,(valReal U k ⟨x,hx⟩ y).mp ⟨z,hz,hy⟩] at hw
  obtain ⟨h,hc⟩ := coding (B := B) Z
  obtain ⟨P,hP⟩ := (existsProduct _ Z A A).exists
  let pred := fun z => ∃ p q f a k b, kuratowski B.r p q z ∧
    kuratowski B.r f a p ∧ kuratowski B.r k b q ∧ SeedOrdinal.passes B h g f a k b
  have defn : D B.r (fun s : Unit → M => pred (s ())) := by
    unfold pred
    repeat' first | apply SeedOrdinal.passesD | apply pairD | apply D.and | apply D.ex
  obtain ⟨_,φ,v,hφ⟩ := Reflection.one (P := pred) defn
  obtain ⟨e,he⟩ := (exactSubset _ Z φ v P).exists
  refine ⟨A,e,⟨domain,?_⟩,fun p hp => (hP p).mp ((he p).mp hp).1⟩
  intro x y wx wy p q hp hq
  rw [← SeedOrdinal.passesReal U Z G hc x y]
  constructor
  · rintro ⟨z,hz,hpq⟩
    obtain ⟨p',q',f,a,k,b,l,m,n,t⟩ := (hφ z).mp ((he z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ hpq l).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ hp m).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ hq n).mp rfl
    exact t
  · intro t
    obtain ⟨z,hz⟩ := (pairExists _ Z p q).exists
    exact ⟨z,(he z).mpr ⟨(hP z).mpr ⟨p,(domain p).mpr ⟨x,hp,wx⟩,
      q,(domain q).mpr ⟨y,hq,wy⟩,hz⟩,(hφ z).mpr ⟨_,_,_,_,_,_,hz,hp,hq,t⟩⟩,hz⟩
end
open ChangeBase
theorem raw : rawExpected.{u} := by
  intro M _ B U Z E g G V
  obtain ⟨A,e,r,_⟩ := boundedRaw U Z E g G V
  exact ⟨A,e,r⟩

noncomputable section

theorem compute : computeExpected.{u,v} := by
  intro M _ X r A e s b n H wf
  have W : WellFounded (fun x y : Below r A => Core.graphValue r e x.val y.val) :=
    Subrelation.wf (fun {x y} h => (H.edges x y).mp h) (InvImage.wf n wf)
  have min : Core.Recursion.minimalProperty r A e := by
    rintro d hd ⟨x,hx⟩
    obtain ⟨p,hp,hm⟩ := W.has_min {p | r p.val d} ⟨⟨x,hd x hx⟩,hx⟩
    exact ⟨_,hp,fun y hy => hm ⟨y,hd y hy⟩ hy⟩
  exact ⟨W,min,fun Z => recursion Z A e min⟩
end

theorem evaluate : evaluateExpected.{u,v,w} := by
  intro M Q B F E R S H K V W T U D pairs A e raw ρ c j hc hj
  have vals (f : Fn B) (g : Fn (supplier B)) (h : R f.val g.val) (i : B.K) :
      R (value f i) (value g (S.k i)) := by
    obtain ⟨_,_,m,l,t⟩ := S.common.val h (readVal f i)
    rw [(S.common.eq m (S.coord i)).mp rfl] at t
    rwa [← (g.property.1.2 _ ((supplier B).identify (S.k i)).property).unique t
      (readVal g _)]
  let RepAt := fun (p : Below B.r A) (f : Fn B) (a : B.Lg) =>
    Within f (V 1) ∧ ∃ g : Fn (supplier B), Within g (W 1) ∧
      R f.val g.val ∧ pairCode (g,S.l a) p.val
  have decode (p : Below B.r A) : ∃ f a, RepAt p f a := by
    obtain ⟨⟨g,b⟩,hp,hg⟩ := (raw.domain p.val).mp p.property
    obtain ⟨y,hy⟩ := S.common.right (D (1+3)).related _ (U.bound 1 g hg)
    let f : Fn B := ⟨y,S.common.rev.graph hy S.cut g.property⟩
    obtain ⟨a,rfl⟩ := S.l.surjective b
    exact ⟨f,a,fun i => (S.common.mem (vals f g hy i) (D 1).related).mpr (hg _),
      g,hg,hy,hp⟩
  choose f a h using decode
  let n := fun p => name F ρ (f p,a p)
  have reads (k : Fn B) (b : B.Lg) (p : Below B.r A) (y : M) (hy : R k.val y)
      (hp : Core.kuratowski B.r y (S.l b).val p.val) : n p = name F ρ (k,b) := by
    obtain ⟨g,_,r,t⟩ := (h p).2
    obtain ⟨u,v⟩ := pairUnique t hp
    have m : f p = k := Subtype.ext ((S.common.eq r hy).mpr u)
    have l : a p = b := S.l.injective (Subtype.ext v)
    unfold n
    rw [m,l]
  have encode (k : Fn B) (b : B.Lg) (hk : Within k (V 1)) :
      ∃ p, n p = name F ρ (k,b) := by
    obtain ⟨y,hy⟩ := S.common.left (D (1+3)).related _ (T.bound 1 k hk)
    let g : Fn (supplier B) := ⟨y,S.common.graph hy S.cut k.property⟩
    have hg : Within g (W 1) := by
      intro i
      obtain ⟨i,rfl⟩ := S.k.surjective i
      exact (S.common.mem (vals k g hy i) (D 1).related).mp (hk i)
    obtain ⟨p,hp⟩ := pairs y (S.l b).val
    exact ⟨⟨p,(raw.domain p).mpr ⟨(g,S.l b),hp,hg⟩⟩,reads k b _ _ hy hp⟩
  refine ⟨n,⟨?_,?_,?_⟩,fun k b p y => reads k b p y⟩
  · intro p q
    obtain ⟨g,hg,u,l⟩ := (h p).2
    obtain ⟨m,hm,v,t⟩ := (h q).2
    unfold n
    rw [member H]
    refine (raw.relation (g,S.l (a p)) (m,S.l (a q)) hg hm _ _ l t).trans ?_
    exact (atoms S H K B.s (supplier B).s (Core.mem 0 1) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) S.common.mem (vals _ _ u) (vals _ _ v) _ _).symm
  · intro x
    rw [hj _ ⟨B.κ,B.lt⟩]
    constructor
    · intro hx
      obtain ⟨k,b,rfl,hk⟩ := boundedName H ρ c hc hx (V := V 1)
        (by intro i; rw [hc]; exact fun _ t => t)
      exact encode k b hk
    · rintro ⟨p,rfl⟩
      unfold n
      rw [member H,memIff H]
      apply (bigTrue F).mono
      intro w _
      change B.s (value (f p) (w (a p))) (value (c (V 1)) (w ⟨B.κ,B.lt⟩))
      rw [hc]
      exact (h p).1 _
  · intro p y hy
    obtain ⟨k,b,rfl,hk⟩ := boundedName H ρ c hc hy (V := V 1)
      (fun i => (D 1).trans _ ((h p).1 i))
    exact encode k b hk

universe l m

theorem identify : identifyExpected.{u,v,m} := by
  intro M X W r A e g s b n t i c E wf C D
  have wf' : WellFounded (fun x y : Below r A => Core.graphValue r e x.val y.val) :=
    Subrelation.wf (fun {x y} h => (E.edges x y).mp h) (InvImage.wf n wf)
  intro p
  induction p using wf'.induction with
  | h p ih =>
    intro y hy
    apply D.ext
    intro z
    rw [D.quotient,D.supplier]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨q,rfl⟩ := E.closed p x hx
      have l := (E.edges q p).mpr hx
      obtain ⟨a,ha⟩ := (C.1.1.2 _ q.property).exists
      exact ⟨a,(C.2 _ p.property y hy a).mpr ⟨_,q.property,l,ha⟩,(ih q l a ha).symm⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨q,hq,l,m'⟩ := (C.2 _ p.property y hy a).mp ha
      exact ⟨_,(E.edges ⟨q,hq⟩ p).mp l,ih ⟨q,hq⟩ l a m'⟩

theorem agreement : agreementExpected.{u,v,t,l,m} := by
  intro M X N Y W _ _ r r' σ s s' b b' t i c i' c' el ext wf wf' D D' A e n n' E E' G k move x hx
  obtain ⟨g,hg⟩ := G
  have h' := (transport el ext A e g hg).1
  obtain ⟨p,rfl⟩ := (E.range x).mp hx
  obtain ⟨y,hy⟩ := (hg.1.1.2 _ p.property).exists
  have hp : r' (σ p.val) (σ A) := (el (Core.mem (0 : Fin 2) 1) ![p.val,A]).mp p.property
  refine ⟨y,identify E wf hg D p y hy,?_⟩
  rw [move p hp]
  let u := ![g,p.val,y]
  exact identify E' wf' h' D' _ _ ((graphFormulas r' (σ ∘ u) 0 1 2).2.1.mp
    ((el (Core.eval 0 1 2) u).mp ((graphFormulas r u 0 1 2).2.1.mpr hy)))


namespace Tests
open ChangeBase.OrdCode ChangeBase.Image
variable {M : Type u} {Q : Type v} {B : Base M Q} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (some (some (some x)))
local notation "up6" x:max => some (some (some (some (some (some x)))))

def hitF (l x a b : α) : Form α := codedF 1 l x ![a,b]
def hit (r : M → M → Prop) (l x a b : M) :=
  Core.truth r (hitF (0 : Fin 4) 1 2 3) ![l,x,a,b]

theorem hitR (r : M → M → Prop) (l x a b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (hitF l x a b) s ↔
      hit r (s l) (s x) (s a) (s b) := by
  let _ := Core.interpret r
  unfold hit Core.truth hitF codedF
  rw [Formula.realize_relabel,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  rcases j with _|(_|i)
  · rfl
  · rfl
  · exact Fin.cases rfl (fun t => by rw [Subsingleton.elim t 0]; rfl) i

theorem hitIff (Z : SupportFragment B) (x : M) (a b : B.Lg) :
    hit B.r B.support x a.val b.val ↔ B.r (B.large.pair a b).val x := by
  exact codedR Z 1 (0 : Fin 4) 1 ![2,3] ![B.support,x,a.val,b.val] rfl
    ![a,b] (by intro i; exact Fin.cases rfl (fun t => by rw [Subsingleton.elim t 0]; rfl) i)

def testF' (κ l g f a k b : α) : Form α :=
  Core.exist (Core.exist (Core.eval (up2 g) v1 v0 ⊓
    (hitF (up2 l) v0 (up2 a) (up2 b) ⊓
      Core.ball (up2 κ) (Core.ball (up3 κ)
        ((hitF (up4 l) v3 v1 v0).iff (Core.exist (Core.exist
          (Core.eval (up6 f) v3 v1 ⊓ (Core.eval (up6 k) v2 v0 ⊓ Core.mem v1 v0)))))))))

def test (r : M → M → Prop) (κ l g f a k b : M) :=
  ∃ x d, Core.graphValue r g x d ∧ hit r l d a b ∧
    ∀ i, r i κ → ∀ j, r j κ →
      (hit r l x i j ↔ ∃ y z, Core.graphValue r f i y ∧ Core.graphValue r k j z ∧ r y z)

theorem testR (r : M → M → Prop) [Nonempty M] (κ l g f a k b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (testF' κ l g f a k b) s ↔
      test r (s κ) (s l) (s g) (s f) (s a) (s k) (s b) := by
  let _ := Core.interpret r
  simp only [testF',test,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,hitR,memR,Option.elim]

theorem testIff (Z : SupportFragment B) {E : Short (supplier B)} {g}
    (G : Graph E g) (a b : Rep (supplier B)) :
    test B.r B.κ B.support g a.1.val a.2.val b.1.val b.2.val ↔
      atom E (supplier B).s a b := by
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  have input (x : M) (X : (supplier B).Input) (hx : Names x X.val)
      (i j : B.K) :
      hit B.r B.support x i.val j.val ↔ B.small.pair i j ∈ X.val := by
    exact (hitIff Z x (B.lift i) (B.lift j)).trans
      ((iff_of_eq (congrArg (fun z => B.r z x) (B.restrictPair i j).symm)).trans (hx.2 _))
  have ev (i j : B.K) :
      (∃ y z, Core.graphValue B.r a.1.val i.val y ∧ Core.graphValue B.r b.1.val j.val z ∧
        B.r y z) ↔ B.r (value a.1 i) (value b.1 j) := by
    constructor
    · rintro ⟨y,z,u,v,h⟩
      rwa [(Codes.valReal U a.1 i y).mp u,(Codes.valReal U b.1 j z).mp v]
    · exact fun h => ⟨_,_,(Codes.valReal U a.1 i _).mpr rfl,(Codes.valReal U b.1 j _).mpr rfl,h⟩
  constructor
  · rintro ⟨x,d,hg,hd,h⟩
    obtain ⟨X,hx,hy⟩ := graphEntry G hg
    refine ⟨_,⟨X,?_,fun _ => Iff.rfl⟩,(hy.2 _).mp ((hitIff Z d a.2 b.2).mp hd)⟩
    intro t
    exact (ev _ _).symm.trans ((h _ (t 0).property _ (t 1).property).symm.trans (input x X hx _ _))
  · rintro ⟨D,⟨X,h,w⟩,hd⟩
    obtain ⟨x,d,hx,hy,hg⟩ := G.1 X
    refine ⟨x,d,hg,(hitIff Z d a.2 b.2).mpr ((hy.2 _).mpr ((w _).mp hd)),?_⟩
    intro i hi j hj
    exact (input x X hx ⟨i,hi⟩ ⟨j,hj⟩).trans
      ((h ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

def validF' (κ l V f a p : α) : Form α :=
  Core.functionGraph f κ ⊓ (Core.mem a l ⊓ (Core.pair f a p ⊓
    Core.ball κ (Core.univ ((Core.eval (up2 f) v1 v0).imp (Core.mem v0 (up2 V))))))

def valid (r : M → M → Prop) (κ l V f a p : M) :=
  Core.graphOn r f κ ∧ r a l ∧ Core.kuratowski r f a p ∧
    ∀ i, r i κ → ∀ y, Core.graphValue r f i y → r y V

theorem validR (r : M → M → Prop) [Nonempty M] (κ l V f a p : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (validF' κ l V f a p) s ↔
      valid r (s κ) (s l) (s V) (s f) (s a) (s p) := by
  let _ := Core.interpret r
  simp only [validF',valid,Core.ball,univClause,Formula.realize_imp,
    Formula.realize_inf,evalReal,fnReal,kurR,memR,Option.elim]

def description (κ l g V A e : α) : Form α :=
  Core.univ ((Core.mem v0 (some A)).iff
    (Core.exist (Core.exist (validF' (up3 κ) (up3 l) (up3 V) v1 v0 v2)))) ⊓
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ
    ((validF' (up6 κ) (up6 l) (up6 V) v5 v4 v3).imp
      ((validF' (up6 κ) (up6 l) (up6 V) v2 v1 v0).imp
        ((Core.eval (up6 e) v3 v0).iff (testF' (up6 κ) (up6 l) (up6 g) v5 v4 v2 v1)))))))))

def describes (r : M → M → Prop) (κ l g V A e : M) :=
  (∀ p, r p A ↔ ∃ f a, valid r κ l V f a p) ∧
  ∀ f a p k b q, valid r κ l V f a p → valid r κ l V k b q →
    (Core.graphValue r e p q ↔ test r κ l g f a k b)

theorem descriptionR (r : M → M → Prop) [Nonempty M] (s : Fin 6 → M) :
    Core.truth r (description (0 : Fin 6) 1 2 3 4 5) s ↔
      describes r (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) := by
  let _ := Core.interpret r
  simp only [Core.truth,description,describes,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,testR,validR,memR,Option.elim]

theorem describesIff (Z : SupportFragment B) {E : Short (supplier B)} {g}
    (G : Graph E g) (V A e : M) :
    describes B.r B.κ B.support g V A e ↔ Raw E V A e := by
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  have pack (x : Rep (supplier B)) (p) (h : pairCode x p) (w : Within x.1 V) :
      valid B.r B.κ B.support V x.1.val x.2.val p := by
    refine ⟨x.1.property,x.2.property,h,?_⟩
    intro i hi y hy
    rw [← (Codes.valReal U x.1 ⟨i,hi⟩ y).mp hy]
    exact w _
  have unpack (f a p) (h : valid B.r B.κ B.support V f a p) :
      ∃ x : Rep (supplier B), x.1.val = f ∧ x.2.val = a ∧ pairCode x p ∧ Within x.1 V := by
    let k : Fn (supplier B) := ⟨f,h.1⟩
    exact ⟨(k,⟨a,h.2.1⟩),rfl,rfl,h.2.2.1,fun i =>
      h.2.2.2 _ i.property _ ((Codes.valReal U k i _).mpr rfl)⟩
  constructor
  · rintro ⟨d,t⟩
    constructor
    · intro p
      refine (d p).trans ?_
      constructor
      · rintro ⟨f,a,h⟩
        obtain ⟨x,_,_,u,v⟩ := unpack f a p h
        exact ⟨x,u,v⟩
      · rintro ⟨x,u,v⟩
        exact ⟨_,_,pack x p u v⟩
    · intro x y u v p q hp hq
      exact (t _ _ _ _ _ _ (pack x p hp u) (pack y q hq v)).trans (testIff Z G x y)
  · intro H
    constructor
    · intro p
      refine (H.domain p).trans ?_
      constructor
      · rintro ⟨x,u,v⟩
        exact ⟨_,_,pack x p u v⟩
      · rintro ⟨f,a,h⟩
        obtain ⟨x,_,_,u,v⟩ := unpack f a p h
        exact ⟨x,u,v⟩
    · intro f a p k b q h l
      obtain ⟨x,rfl,rfl,hp,u⟩ := unpack f a p h
      obtain ⟨y,rfl,rfl,hq,v⟩ := unpack k b q l
      exact (H.relation x y u v p q hp hq).trans (testIff Z G x y).symm
end Tests

open Tests in
theorem moveRaw : moveRawExpected.{u,v,t,l} := by
  intro M Q N P B C π σ S E G g h k V A e
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  let v := ![B.κ,B.support,g,V,A,e]
  rw [← describesIff S.supply h,← describesIff S.supply' k,← S.critical,← S.support]
  exact (descriptionR B.r v).symm.trans
    ((S.right _ v).trans (descriptionR C.r (σ ∘ v)))

theorem available : availableExpected.{u,v,w} := by
  intro M _ Q B F E ρ D Z g G
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  obtain ⟨A,e,h⟩ := raw U Z E g G (D.W 1)
  obtain ⟨n,H,_⟩ := evaluate D.shared D.groundFragment D.supplierFragment D.V D.W
    D.left D.right D.common (fun x y => (pairExists B.r Z x y).exists) A e h
    ρ D.c D.j D.constant D.image
  exact ⟨A,e,h,(compute H D.wf).2.2 Z⟩

section
open Tests
private def availableF : TupleForm 4 :=
  Core.exist (Core.exist
    (description (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some none) none ⊓ Formula.relabel ![some none,none] existence))

private theorem availableReal {M : Type u} [Nonempty M] (r : M → M → Prop) (v : Fin 4 → M) :
    Core.truth r availableF v ↔ ∃ A e, describes r (v 0) (v 1) (v 2) (v 3) A e ∧
      ∃ g, Computes r A e g := by
  let _ := Core.interpret r
  unfold Core.truth availableF
  rw [existClause]
  apply exists_congr
  intro A
  rw [existClause]
  apply exists_congr
  intro e
  rw [Formula.realize_inf,Formula.realize_relabel]
  apply and_congr _ (existenceReal r _)
  simp only [description,describes,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,testR,validR,OrdCode.memR,Option.elim]

theorem reflectAvailable : reflectAvailableExpected.{u,v,t,l} := by
  intro M Q N P B C σ el hκ hs hb hc E G g u v V
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  let a := ![B.κ,B.support,g,V]
  unfold Available
  simp_rw [← describesIff hb u,← describesIff hc v]
  rw [← hκ,← hs]
  exact (availableReal B.r a).symm.trans ((el availableF a).trans (availableReal C.r (σ ∘ a)))

theorem pairsOfSupport {M : Type u} {Q : Type v} {B : Base M Q}
    (Z : SupportFragment B) (x y : M) : ∃ p, Core.kuratowski B.r x y p := by
  let _ : Nonempty M := ⟨B.κ⟩
  have mk := (pairingSemantics B.r).mp Z.1
  obtain ⟨i,hi⟩ := mk x x
  obtain ⟨k,hk⟩ := mk x y
  obtain ⟨p,hp⟩ := mk i k
  exact ⟨p,i,hi,k,hk,hp⟩

theorem copy : copyExpected.{u,v,t,w,z,l,m} := by
  intro M Q N P U B C π σ S F E ρ G I δ D D' g h h' level agree ext t i c i' c' L L' f a k hf ha hk src
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  obtain ⟨A,e,r,hcalc⟩ := src.elim (fun Z => available D Z g h) id
  have r' := (moveRaw S h h' _ _ _).mp r
  rw [level] at r'
  obtain ⟨n,H,read⟩ := evaluate D.shared D.groundFragment D.supplierFragment D.V D.W
    D.left D.right D.common (pairsOfSupport S.supply) A e r ρ D.c D.j D.constant D.image
  obtain ⟨n',H',read'⟩ := evaluate D'.shared D'.groundFragment D'.supplierFragment D'.V D'.W
    D'.left D'.right D'.common (pairsOfSupport S.supply') _ _ r' δ D'.c D'.j D'.constant D'.image
  apply agreement S.right ext D.wf D'.wf L L' H H' hcalc k
  intro p hp
  obtain ⟨⟨q,b⟩,pq,wq⟩ := (r.domain p.val).mp p.property
  obtain ⟨x,hx⟩ := D.shared.common.right (D.common 4).related _ (D.right.bound 1 q wq)
  let X : Fn B := ⟨x,D.shared.common.rev.graph hx D.shared.cut q.property⟩
  have smallX := (D.shared.common.mem hx (D.common 4).related).mpr (D.right.bound 1 q wq)
  obtain ⟨b,rfl⟩ := D.shared.l.surjective b
  rw [read X b p _ hx pq,hk]
  symm
  apply read' (f X) (a b) _ (σ q.val)
  · rw [hf]
    exact agree x q.val hx smallX
  · change Core.kuratowski C.r (σ q.val) _ (σ p.val)
    rw [D'.seed,ha,← D.seed b]
    let u := ![q.val,(D.shared.l b).val,p.val]
    exact (graphFormulas C.r (σ ∘ u) 0 1 2).1.mp
      ((S.right (Core.pair 0 1 2) u).mp ((graphFormulas B.r u 0 1 2).1.mpr pq))
end

section
open Core Core.ClassRec
open private Stage.closure Stage.graphIn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
open private levelInduction levelContains from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem size : sizeExpected.{u} := by
  intro M _ B U Z₀ ac hi r q hh K hK E V A e raw hv
  have Z : modelsZF B.r := Z₀
  have sizes := rankSizes B.r Z ac (fun _ => B.support) () hi q Fin.elim0 _ hh
  have ord := hh.2.1 _ _ hK
  have levels := levelInduction Z ord hh (fun a X ha hX ih =>
    ⟨sizes.1 a X ha hX,levelContains Z hh hX (fun b Y hb hY => (ih b Y hb hY).2)⟩)
  have incl := levelContains Z hh hK (fun b Y hb hY => (levels b Y hb hY).2)
  obtain ⟨L,hL,C⟩ := Stage.closure Z ac (fun _ => B.support) () hi q Fin.elim0 r hh
  have eq := (hh.2.2.1 B.support ord).unique hL hK
  subst L
  have sub : setIncl B.r A K := by
    intro p hp
    obtain ⟨⟨f,a⟩,⟨i,hi,j,hj,hp'⟩,w⟩ := (raw.domain p).mp hp
    have fk := Stage.graphIn C Z (incl _ B.lt) ((Codes.fnReal U _).mpr f.property) (by
      intro x y h
      have hx := ((Codes.fnReal U _).mpr f.property).1.1 x |>.mpr ⟨y,h⟩
      have hw : B.s (value f ⟨x,hx⟩) V := w _
      rw [U.rel,(Codes.valReal U f ⟨x,hx⟩ y).mp h] at hw
      exact C.tr V hv y hw)
    exact C.pair (C.pair fk fk hi) (C.pair fk (incl _ a.property) hj) hp'
  have card := (sizes.2 K hK).2
  exact ⟨sub,card,injectionTrans Z (inclusionInjection Z sub) (sizeInjections Z card.2.1).1⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" x:max => some (some (some (some x)))

theorem rank : rankExpected.{u} := by
  intro M _ r Z₀ ac A e g h wf κ δ succ small q R
  have Z : modelsZF r := Z₀
  obtain ⟨d,⟨card,_⟩,_⟩ := cardinalExists r Z ac A
  obtain ⟨f,hf,onto,inj⟩ := card.2.1
  let p : Rel 2 := Core.exist (Core.exist (Core.eval (up4 0) v1 v3 ⊓
    (Core.eval (up4 1) v1 v0 ⊓ HierarchyProof.closedApp q v0 v2)))
  have spec (i z) : instanceRel r p ![f,g] i z ↔
      ∃ x y, graphValue r f x i ∧ graphValue r g x y ∧ instanceRel r q Fin.elim0 y z := by
    let _ := Core.interpret r
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,
      evalReal,HierarchyProof.closedReal,Option.elim]
    rfl
  have total (i) (hi : r i d) : ∃! z, instanceRel r p ![f,g] i z := by
    obtain ⟨x,hx⟩ := (onto i).mp hi
    obtain ⟨y,hy,uy⟩ := h.1.1.2 x ((hf.1.1 x).mpr ⟨i,hx⟩)
    obtain ⟨z,hz,uz⟩ := R.1 y
    refine ⟨z,(spec i z).mpr ⟨x,y,hx,hy,hz⟩,?_⟩
    intro t ht
    obtain ⟨x',y',hx',hy',ht'⟩ := (spec i t).mp ht
    obtain rfl := inj _ _ _ hx' hx
    obtain rfl := uy _ hy'
    exact uz _ ht'
  obtain ⟨s,hs,vals⟩ := (exactGraph r Z p ![f,g] d total).exists
  obtain ⟨b,hb⟩ := (existsRange r Z s).exists
  have member (x y z) (hy : graphValue r g x y) (hz : instanceRel r q Fin.elim0 y z) :
      r z b := by
    obtain ⟨i,hi⟩ := (hf.1.1 x).mp ((h.1.1.1 x).mpr ⟨y,hy⟩)
    exact (hb z).mpr ⟨i,(vals i z).mpr ⟨(onto i).mpr ⟨_,hi⟩,
      (spec i z).mpr ⟨x,y,hi,hy,hz⟩⟩⟩
  have lower (x : Below r A) : ∀ y z, graphValue r g x.val y →
      instanceRel r q Fin.elim0 y z → setIncl r z b := by
    induction x using wf.induction with
    | h x ih =>
      intro y z hy hz t ht
      obtain ⟨u,hu,v,hv,m⟩ := ((R.2 y z hz).2.1 t).mp ht
      obtain ⟨j,hj,l,o⟩ := (h.2 _ x.property _ hy _).mp hu
      rcases m with lt|rfl
      · exact ih ⟨j,hj⟩ l u v o hv t lt
      · exact member j u _ o hv
  have bd := injectionTrans Z (rangeInj Z card.1 hs hb)
    (injectionTrans Z (sizeInjections Z card.2.1).2 small)
  intro x y z hy hz
  have hx := (h.1.1.1 x).mpr ⟨y,hy⟩
  exact ((successorBounds r Z κ δ succ).2.2 z).mpr
    ⟨(R.2 _ _ hz).1,injectionTrans Z (inclusionInjection Z (lower ⟨x,hx⟩ y z hy hz)) bd⟩
end

theorem cut : cutExpected.{u,v,t,w,l,m} := by
  intro M Q B F E ρ D N Y U σ r i c i' c' k C inj agr
  let s := edge F ρ
  let top := D.j B.cut
  let : Nonempty (Ult F ρ) := ⟨top⟩
  obtain ⟨I,L⟩ := SeedOrdinal.seeds D.groundFragment F ρ D.c D.j D.constant D.image
  let seed := fun a : B.Lg => name F ρ (I,a)
  have ord : Core.isOrdSet s top :=
    (ordinalRealize s (fun _ => top) ()).2.1.mp L.height.1
  have fix (a : B.Lg) : c (seed a) = i a.val := by
    have aux (x : Ult F ρ) : ∀ b, x = seed b → c x = i b.val := by
      induction x using D.wf.induction with
      | h x ih =>
        rintro b rfl
        apply C.ext
        intro z
        rw [C.quotient,C.supplier]
        constructor
        · rintro ⟨y,hy,rfl⟩
          obtain ⟨d,hd,e⟩ := (L.initial b y).mp hy
          exact ⟨d.val,hd,(ih y hy d e).symm⟩
        · rintro ⟨y,hy,rfl⟩
          let d : B.Lg := ⟨y,(SeedOrdinal.transitive B.large.ord) _ b.property y hy⟩
          have hd := (L.initial b (seed d)).mpr ⟨d,hy,rfl⟩
          exact ⟨_,hd,ih _ hd d rfl⟩
    exact aux _ a rfl
  have initial : ∃ b, (b = top ∨ s b top) ∧ ∀ x, s x b ↔ ∃ a, x = seed a := by
    let bad := {x | s x top ∧ ¬ ∃ a, x = seed a}
    by_cases ex : bad.Nonempty
    · obtain ⟨b,⟨hb,miss⟩,min⟩ := D.wf.has_min bad ex
      refine ⟨b,.inr hb,fun x => ⟨?_,?_⟩⟩
      · intro h
        by_contra o
        exact min x ⟨ord.1 _ hb x h,o⟩ h
      · rintro ⟨a,rfl⟩
        rcases ord.2.2.2.1 _ (L.height.2 a) b hb with e|h|h
        · exact (miss ⟨a,e.symm⟩).elim
        · exact h
        · obtain ⟨d,_,e⟩ := (L.initial a b).mp h
          exact (miss ⟨d,e⟩).elim
    · refine ⟨top,.inl rfl,fun x => ⟨?_,?_⟩⟩
      · intro h
        by_contra o
        exact ex ⟨x,h,o⟩
      · rintro ⟨a,rfl⟩
        exact L.height.2 a
  obtain ⟨b,hb,init⟩ := initial
  have eq : c b = i B.support := by
    apply C.ext
    intro z
    rw [C.quotient,C.supplier]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,rfl⟩ := (init x).mp hx
      exact ⟨_,a.property,(fix a).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let a : B.Lg := ⟨x,hx⟩
      exact ⟨_,(init _).mpr ⟨a,rfl⟩,fix a⟩
  have through : s b (D.j (D.V 1)) := by
    let a : B.Lg := ⟨B.κ,B.lt⟩
    unfold s
    rw [D.image _ a]
    rcases hb with rfl|h
    · unfold top
      rw [D.image _ a,member D.groundFragment,memIff D.groundFragment]
      apply (bigTrue F).mono
      intro w _
      change B.s (value (D.c B.cut) (w a)) (value (D.c (D.V 1)) (w a))
      rw [D.constant,D.constant]
      exact D.left.power 0 _ D.left.start
    · unfold s top at h
      obtain ⟨_,x,rfl⟩ := b
      change edge F ρ (name F ρ x) (D.j B.cut) at h
      change edge F ρ (name F ρ x) (name F ρ (D.c (D.V 1),a))
      rw [D.image _ a,member D.groundFragment,memIff D.groundFragment] at h
      rw [member D.groundFragment,memIff D.groundFragment]
      apply h.mono
      intro w hw
      change B.s (atWorld x w) (value (D.c B.cut) (w a)) at hw
      change B.s (atWorld x w) (value (D.c (D.V 1)) (w a))
      rw [D.constant] at hw ⊢
      exact D.left.mono 0 _ (D.left.start _ hw)
  obtain ⟨y,hy,mv⟩ := agr b through
  have e := inj (hy.symm.trans eq)
  subst y
  refine ⟨b,eq,mv,hb,?_⟩
  intro p hp x z hx hz y hxy
  obtain ⟨a,rfl⟩ := (init z).mp hz
  obtain ⟨_,u,rfl⟩ := x
  have h : Big F (fun w => rankTest B.s p (atWorld u w) (atWorld (I,a) w)) := by
    have t := (truthBig D.groundFragment F ρ p ![u,(I,a)])
    have o : name F ρ ∘ ![u,(I,a)] = ![name F ρ u,seed a] := by
      funext j
      exact Fin.cases rfl (fun l => by rw [Subsingleton.elim l 0]; rfl) j
    rw [o] at t
    apply (t.mp hx).mono
    intro w hw
    have ew : vals ![u,(I,a)] w = ![atWorld u w,atWorld (I,a) w] := by
      funext j
      exact Fin.cases rfl (fun l => by rw [Subsingleton.elim l 0]; rfl) j
    rwa [ew] at hw
  have below : s (name F ρ u) (D.j (D.V 1)) := by
    unfold s
    rw [D.image _ a,member D.groundFragment,memIff D.groundFragment]
    apply h.mono
    intro w hw
    change B.s (atWorld u w) (value (D.c (D.V 1)) (w a))
    rw [D.constant]
    apply hp _ _ hw
    change B.s (value I (w a)) B.cut
    rw [L.identity]
    exact (B.identify _).property
  obtain ⟨y',hy',m⟩ := agr _ below
  rwa [inj (hxy.symm.trans hy')]


theorem bounded : boundedExpected.{u,v,w} := by
  intro M _ Q B F E ρ D Z ac hi g G r q hh K L δ succ hK hL hv
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  obtain ⟨A,e,h,he⟩ := boundedRaw U Z E g G (D.W 1)
  obtain ⟨sub,_,sm⟩ := size U Z ac hi r q hh K hK h hv
  obtain ⟨n,H,_⟩ := evaluate D.shared D.groundFragment D.supplierFragment D.V D.W
    D.left D.right D.common (fun x y => (pairExists B.r Z x y).exists) A e h
    ρ D.c D.j D.constant D.image
  obtain ⟨wf,_,recursion'⟩ := compute H D.wf
  obtain ⟨f,hf⟩ := recursion' Z
  refine ⟨A,e,f,h,hf,sub,he,?_⟩
  intro p hp
  obtain ⟨x,hx,y,hy⟩ := hf.1.2 p hp
  obtain ⟨z,hz,_⟩ := hh.1.1 y
  exact ⟨x,hx,y,((hh.2.2.2.1 δ L hL).2.2.2.2.2 _ _ hz).mpr
    (rank Z ac hf wf B.support δ succ sm r hh.1 x y z ⟨p,hp,hy⟩ hz),hy⟩

theorem room : roomExpected.{u,v} := by
  intro M Q B β V ord L tr
  let _ : Nonempty Q := ⟨B.cut⟩
  have o := (ordinalRealize B.s (fun _ => β) ()).2.1.mp ord
  constructor
  · intro a b ha sub
    obtain ⟨i,hi⟩ := (L.cover a).mp ha
    obtain ⟨j,hj⟩ := L.power i
    exact (L.cover b).mpr ⟨j,hj b (fun x hx => tr i a hi x (sub x hx))⟩
  intro a b e ha hb he
  obtain ⟨i,hi⟩ := (L.cover _).mp ha
  obtain ⟨j,hj⟩ := (L.cover _).mp hb
  obtain ⟨k,u,v⟩ : ∃ k, Sub B.s a (L.stage k) ∧ Sub B.s b (L.stage k) := by
    rcases o.2.2.2.1 i.val i.property j.val j.property with h|h|h
    · obtain rfl := Subtype.ext h
      exact ⟨i,tr i a hi,tr i b hj⟩
    · exact ⟨j,fun x hx => L.mono i j h x (tr i a hi x hx),tr j b hj⟩
    · exact ⟨i,tr i a hi,fun x hx => L.mono j i h x (tr j b hj x hx)⟩
  obtain ⟨l,p⟩ := L.power k
  obtain ⟨m,q⟩ := L.power l
  obtain ⟨n,t⟩ := L.power m
  apply (L.cover e).mpr
  refine ⟨n,t _ ?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,a',ha',b',hb',h⟩ := he z hz
  apply q
  intro w hw
  rcases (h w).mp hw with rfl|rfl
  · apply p
    intro d hd
    rcases (ha' d).mp hd with rfl|rfl <;> exact u _ hx
  · apply p
    intro d hd
    rcases (hb' d).mp hd with rfl|rfl
    · exact u _ hx
    · exact v _ hy


namespace Inclusion
noncomputable section
variable {M : Type u} {Q : Type v} {N : Type t} {P : Type l}
    {B : Base M Q} {C : Base N P} {i : M → N} (D : Inclusion B C i)
include D

theorem mem (x y : M) : B.r x y ↔ C.r (i x) (i y) := D.diagram.mem rfl rfl

theorem pair (x y z : M) : Core.kuratowski B.r x y z ↔ Core.kuratowski C.r (i x) (i y) (i z) := by
  constructor
  · intro h
    obtain ⟨_,_,rfl,rfl,t⟩ := D.diagram.pair (show i z = i z from rfl) h
    exact t
  · intro h
    obtain ⟨a,b,u,v,t⟩ := D.diagram.rev.pair (show i z = i z from rfl) h
    rwa [(D.diagram.eq u rfl).mpr rfl,(D.diagram.eq v rfl).mpr rfl] at t

theorem graph (f x y : M) : Core.graphValue B.r f x y ↔ Core.graphValue C.r (i f) (i x) (i y) := by
  constructor
  · rintro ⟨z,hz,p⟩
    exact ⟨_,(D.mem z f).mp hz,(D.pair x y z).mp p⟩
  · rintro ⟨z,hz,p⟩
    obtain ⟨z,rfl⟩ := D.diagram.right (show i f = i f from rfl) z hz
    exact ⟨_,(D.mem z f).mpr hz,(D.pair x y z).mpr p⟩

def move (f : Fn (supplier B)) : Fn (supplier C) :=
  ⟨i f.val,D.diagram.graph (show i f.val = i f.val from rfl) D.critical f.property⟩

theorem value_eq (f : Fn (supplier B)) (x : B.K) :
    i (value f x) = value (D.move f) (D.k x) := by
  have u : UniverseBase (supplier C) := ⟨rfl,rfl,fun _ => rfl⟩
  symm
  apply (Codes.valReal u (D.move f) (D.k x) _).mp
  change Core.graphValue C.r (i f.val) (D.k x).val _
  rw [← D.small]
  exact (D.graph _ _ _).mp (readVal f x)

theorem within_iff (f : Fn (supplier B)) (V : M) :
    Within f V ↔ Within (D.move f) (i V) := by
  constructor
  · intro h j
    obtain ⟨x,rfl⟩ := D.k.surjective j
    rw [← D.value_eq]
    exact (D.mem _ _).mp (h x)
  · intro h j
    apply (D.mem _ _).mpr
    rw [D.value_eq f j]
    exact h _

theorem atom_iff (H : Fragment (supplier B))
    {E : Short (supplier B)} {F : Short (supplier C)} {g}
    (G : Graph E g) (G' : Graph F (i g))
    (f m : Fn (supplier B)) (a b : B.Lg) :
    atom E (supplier B).s (f,a) (m,b) ↔
    atom F (supplier C).s (D.move f,D.a a) (D.move m,D.a b) := by
  obtain ⟨T,hT⟩ := mapsAll H E (Core.mem (0 : Fin 2) 1) ![f,m]
  change (supplier B).Maps E.image 2 (fun t => B.r (value f (t 0)) (value m (t 1))) T at hT
  obtain ⟨X,hx,ht⟩ := hT
  obtain ⟨x,y,u,v,t⟩ := G.1 X
  obtain ⟨Y,u',v'⟩ := graphEntry G' ((D.graph _ _ _).mp t)
  have hy (w : Fin 2 → C.K) :
      C.r (value (D.move f) (w 0)) (value (D.move m) (w 1)) ↔ C.small.pair (w 0) (w 1) ∈ Y.val := by
    obtain ⟨j,hj⟩ := D.k.surjective (w 0)
    obtain ⟨k,hk⟩ := D.k.surjective (w 1)
    rw [← hj,← hk,← D.value_eq,← D.value_eq,← D.mem]
    have eq : i (B.small.pair j k).val = (C.small.pair (D.k j) (D.k k)).val := by
      have lift (z) : D.a (B.lift z) = C.lift (D.k z) :=
        Subtype.ext ((D.large _).symm.trans (D.small _))
      rw [B.restrictPair,C.restrictPair,D.large,D.pairs]
      exact congrArg Subtype.val (congrArg₂ C.large.pair (lift j) (lift k))
    exact (hx ![j,k]).trans ((u.2 _).symm.trans ((D.mem _ _).trans
      (by change C.r (i (B.small.pair j k).val) (i x) ↔ _; rw [eq]; exact u'.2 _)))
  have hY : (supplier C).Maps F.image 2
      (fun w => C.r (value (D.move f) (w 0)) (value (D.move m) (w 1)))
      (fun w => C.large.pair (w 0) (w 1) ∈ F.image Y) :=
    ⟨Y,hy,fun _ => Iff.rfl⟩
  refine (testValue (F := E) (D := T) ⟨X,hx,ht⟩ ![a,b]).trans
    (Iff.trans ?_ (testValue (F := F) hY ![D.a a,D.a b]).symm)
  have l := (D.mem (B.large.pair a b).val y)
  rw [D.large,D.pairs] at l
  exact (ht _).trans ((v.2 _).symm.trans (l.trans (v'.2 _)))
end
end Inclusion

theorem restrictCalculation : restrictCalculationExpected.{u,v,t,l} := by
  intro M Q N P B C i D H E F g G G' V A e h R L
  constructor
  · constructor
    · intro p
      refine (D.mem p A).trans ((R.domain (i p)).trans ?_)
      constructor
      · rintro ⟨⟨f,a⟩,hp,w⟩
        obtain ⟨x,y,u,v,hy⟩ := D.diagram.rev.pair (show i p = i p from rfl) hp
        have ux : i x = f.val := u
        have vy : i y = a.val := v
        let b : B.Lg := ⟨y,(D.diagram.mem vy D.support).mpr a.property⟩
        let k : Fn (supplier B) := ⟨x,D.diagram.rev.graph ux D.critical f.property⟩
        have eq : D.move k = f := Subtype.ext ux
        exact ⟨(k,b),hy,(D.within_iff k V).mpr (eq.symm ▸ w)⟩
      · rintro ⟨⟨f,a⟩,hp,w⟩
        refine ⟨(D.move f,D.a a),?_,(D.within_iff _ _).mp w⟩
        change Core.kuratowski C.r (i f.val) (D.a a).val (i p)
        rw [← D.large a]
        exact (D.pair _ _ _).mp hp
    · rintro ⟨f,a⟩ ⟨k,b⟩ u v p q hp hq
      have up (f : Fn (supplier B)) (a : B.Lg) (p : M) (h : pairCode (f,a) p) :
          pairCode (D.move f,D.a a) (i p) := by
        change Core.kuratowski C.r (i f.val) (D.a a).val (i p)
        rw [← D.large]
        exact (D.pair _ _ _).mp h
      exact (D.graph e p q).trans ((R.relation _ _ ((D.within_iff f V).mp u)
        ((D.within_iff k V).mp v) _ _ (up f a p hp) (up k b q hq)).trans
          (D.atom_iff H G G' f k a b).symm)
  · refine ⟨D.diagram.rev.graph (show i h = i h from rfl) (show i A = i A from rfl) L.1,?_⟩
    intro x hx y hy z
    refine (D.mem z y).trans ((L.2 _ ((D.mem x A).mp hx) _ ((D.graph h x y).mp hy) _).trans ?_)
    constructor
    · rintro ⟨p,hp,he,hg⟩
      obtain ⟨p,rfl⟩ := D.diagram.right (show i A = i A from rfl) p hp
      exact ⟨p,(D.mem p A).mpr hp,(D.graph e p x).mpr he,(D.graph h p z).mpr hg⟩
    · rintro ⟨p,hp,he,hg⟩
      exact ⟨_,(D.mem p A).mp hp,(D.graph e p x).mp he,(D.graph h p z).mp hg⟩


section
open Core Core.ClassRec
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem levelMem {M : Type u} [Nonempty M] {r R V : M → M → Prop}
    (Z : modelsZF r) (H : hierarchy r R V) {a A b B : M}
    (ha : V a A) (hb : V b B) (lt : r a b) : r A B := by
  have ob := H.2.1 _ _ hb
  obtain ⟨d,od,h⟩ := HierarchyProof.successorOrd Z (H.2.1 _ _ ha)
  obtain ⟨D,hD,_⟩ := H.2.2.1 d od
  have ad := ((H.2.2.2.1 a A ha).2.2.1 d D hD h A).mpr (fun _ u => u)
  have sub : setIncl r d b := by
    intro x hx
    rcases (h x).mp hx with u|rfl
    · exact ob.1 a lt x u
    · exact lt
  rcases (ordinalComparison _ Z _ _ od ob).2.2.2.1.mp sub with u|rfl
  · exact (H.2.2.2.1 d D hD).2.2.2.2.1 b B hb u A ad
  · exact (H.2.2.1 _ od).unique hD hb ▸ ad

theorem segment : segmentExpected.{u,v,t,w,l} := by
  intro M Q N _ P B C i inc fr E G F ρ D g hg hg' Z ac hi r q hh α V hα hw eq δ β T succ hβ ht L tr im
  obtain ⟨K,hK,_⟩ := hh.2.2.1 _ succ.1.1
  obtain ⟨J,hJ,_⟩ := hh.2.2.1 _ succ.2.1.1
  obtain ⟨A,e,h,raw,comp,sub,rel,gr⟩ :=
    bounded D Z ac hi _ hg' r q hh K J δ succ hK hJ (levelMem Z hh hw hK hα)
  have ob : IsOrdinal C.r β := (ordinalRealize C.r (fun _ => β) ()).2.1.mpr (hh.2.1 _ _ ht)
  obtain ⟨subs,rels⟩ := room (B := supplier C) ob L tr
  have jt := levelMem Z hh hJ ht hβ
  have kt := levelMem Z hh hK ht ((hh.2.1 _ _ ht).1 δ hβ _ succ.2.2.1)
  have at' := subs K A kt sub
  obtain ⟨a,rfl⟩ := (im A).mp at'
  obtain ⟨b,rfl⟩ := (im e).mp (rels _ _ e at' at' rel)
  obtain ⟨c,rfl⟩ := (im h).mp (rels _ _ h at' jt gr)
  rw [← eq] at raw
  obtain ⟨u,v⟩ := restrictCalculation inc fr hg hg' V a b c raw comp
  exact ⟨a,b,u,c,v⟩
end

namespace SegmentTruth
open ChangeBase.OrdCode
variable {M : Type u} {Q : Type v} {B : Base M Q}

theorem decoder (sep : Sep B.s B.cut) (P : OrdCode.Presents B.ground projections) :
    Decoders B := by
  intro n
  let t : Fin (n+1) → Option (Fin (n+1) ⊕ Fin 1) := fun i => some (.inl i)
  let b : Option (Fin (n+1) ⊕ Fin 1) := some (.inr 0)
  let d := (Formula.iInf fun i => Core.mem (t i) b) ⊓ tupleF projections n b none t
  refine ⟨1,d,fun _ => B.cut,?_⟩
  intro x z
  let _ := Core.interpret B.s
  let v := fun i : Option (Fin (n+1) ⊕ Fin 1) =>
    i.elim (ground (tuple B.small.pair n x)) (Sum.elim z (fun _ => B.cut))
  have eq : tuple B.ground.pair n (B.identify ∘ x) = B.identify (tuple B.small.pair n x) := by
    clear v z d t
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [PreExtender.tuple,B.samePair,Function.comp_apply]
      rw [← ih (fun i => x i.castSucc)]
      rfl
  unfold Core.truth d
  rw [Formula.realize_inf,Formula.realize_iInf]
  constructor
  · rintro ⟨h,u⟩
    let y : Fin (n+1) → Below B.s B.cut := fun i => ⟨z i,h i⟩
    have e : B.identify (tuple B.small.pair n x) = tuple B.ground.pair n y :=
      Subtype.ext ((tupleR sep P n b none t v rfl y (fun _ => rfl)).mp u)
    rw [← eq] at e
    have same := (B.ground.tuple_bijective n).1 e
    exact funext fun i => (congrArg Subtype.val (congrFun same i)).symm
  · rintro rfl
    refine ⟨fun i => (B.identify (x i)).property,?_⟩
    apply (tupleR sep P n b none t _ rfl (B.identify ∘ x) (fun _ => rfl)).mpr
    exact congrArg Subtype.val eq.symm

theorem uniqueCode {s : Q → Q → Prop} {b : Q} (o : IsOrdinal s b) (wf : WellFounded s)
    {e f : Q → Q → Q → Prop} (A : Valid s b e) (B : Valid s b f) :
    ∀ z, s z b → ∀ x, s x b → ∀ y, s y b → e x y z → f x y z := by
  let _ : Nonempty Q := ⟨b⟩
  obtain ⟨_,_,irr,tri,_⟩ := (ordinalRealize s (fun _ => b) ()).2.1.mp o
  intro z
  induction z using wf.induction with
  | h z ih =>
    intro hz x hx y hy u
    obtain ⟨w,hw,v⟩ := B.1 x hx y hy
    rcases tri z hz w hw with rfl|h|h
    · exact v
    · obtain ⟨i,hi,j,hj,m⟩ := B.2.1 _ hz
      obtain ⟨d,hd,n⟩ := A.1 i hi j hj
      have dz := (A.2.2 _ hi _ hj _ hd _ hx _ hy _ hz n u).mpr
        ((B.2.2 _ hi _ hj _ hz _ hx _ hy _ hw m v).mp h)
      have lt := (B.2.2 _ hi _ hj _ hd _ hi _ hj _ hz (ih d dz hd i hi j hj n) m).mp dz
      exact (irr z hz ((B.2.2 _ hi _ hj _ hz _ hi _ hj _ hz m m).mpr lt)).elim
    · obtain ⟨i,hi,j,hj,m⟩ := A.2.1 _ hw
      have lt := (A.2.2 _ hi _ hj _ hw _ hx _ hy _ hz m u).mp h
      exact (irr w hw ((B.2.2 _ hi _ hj _ hw _ hx _ hy _ hw (ih w h hw i hi j hj m) v).mpr lt)).elim

def projectionsExist : TupleForm 1 :=
  Core.exist (Core.exist (validF projections (some (some 0)) (some none) none))

theorem projectionsReal (s : Q → Q → Prop) [Nonempty Q] (v : Fin 1 → Q) :
    Core.truth s projectionsExist v ↔ ∃ f g, Valid s (v 0) (entry s projections f g) := by
  let _ := Core.interpret s
  simp only [Core.truth,projectionsExist,existClause,validR,Option.elim]

theorem ofProjections [Nonempty Q] (wf : WellFounded B.s) (I : Instances B.s B.cut)
    (sep : ∀ n (p : Form (Option (Fin n))), Core.satisfies B.s (Core.separation p) default)
    (h : Core.truth B.s projectionsExist (fun _ => B.cut)) : Fragment B := by
  obtain ⟨f,g,A⟩ := (projectionsReal _ _).mp h
  let e := fun x y z => ∃ i j : Below B.s B.cut, i.val = x ∧ j.val = y ∧
    (B.ground.pair i j).val = z
  have E : Valid B.s B.cut e := by
    constructor
    · intro x hx y hy
      exact ⟨_,(B.ground.pair ⟨x,hx⟩ ⟨y,hy⟩).property,_,_,rfl,rfl,rfl⟩
    constructor
    · intro z hz
      obtain ⟨i,j,hij⟩ := B.ground.onto ⟨z,hz⟩
      exact ⟨_,i.property,_,j.property,i,j,rfl,rfl,congrArg Subtype.val hij⟩
    · rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨i,j,rfl,rfl,rfl⟩ ⟨k,l,rfl,rfl,rfl⟩
      exact B.ground.order i j k l
  have P : OrdCode.Presents B.ground projections := by
    refine ⟨f,g,fun i j k => ?_⟩
    constructor
    · intro u
      obtain ⟨a,b,ha,hb,hk⟩ := uniqueCode B.ground.ord wf A E _ k.property _ i.property _ j.property u
      rw [← Subtype.ext ha,← Subtype.ext hb]
      exact Subtype.ext hk
    · intro u
      exact uniqueCode B.ground.ord wf E A _ k.property _ i.property _ j.property
        ⟨i,j,rfl,rfl,congrArg Subtype.val u⟩
  apply fragmentOfInstances (decoder (fun n p v =>
    (separationSemantics B.s p).mp (sep n p) B.cut v) P)
  · rintro n p v _ ⟨rfl,_⟩
    exact I n p v
  · exact fun n p => sep _ _
end SegmentTruth

namespace SegmentTruth
open ChangeBase.OrdCode
variable {M : Type u} {Q : Type v} {B : Base M Q}

theorem before {s : Q → Q → Prop} {V : Q} (x y a b : Below s V) :
    PairBefore (fun i j : Below s V => s i.val j.val) x y a b ↔
    PairBefore s x.val y.val a.val b.val := by
  let r := fun i j : Below s V => s i.val j.val
  have mx (i j k : Below s V) : Maximum r i j k ↔ Maximum s i.val j.val k.val := by
    simp only [Maximum,Subtype.ext_iff,r]
  have val (i j : Below s V) (k) (h : Maximum s i.val j.val k) : s k V := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact i.property
    · exact j.property
  constructor
  · rintro ⟨u,v,h,k,l⟩
    refine ⟨_,_,(mx _ _ _).mp h,(mx _ _ _).mp k,?_⟩
    simpa only [Subtype.ext_iff] using l
  · rintro ⟨u,v,h,k,l⟩
    refine ⟨⟨u,val x y u h⟩,⟨v,val a b v k⟩,(mx _ _ _).mpr h,(mx _ _ _).mpr k,?_⟩
    simpa only [Subtype.ext_iff] using l

theorem segProj (H : Fragment B) {β V} (L : LimitRank B β V)
    (tr : Trans B.s V) :
    Core.truth (fun x y : Below B.s V => B.s x.val y.val) projectionsExist
      (fun _ => ⟨B.cut,L.ordinals _ L.above⟩) := by
  let U := Below B.s V
  let a : U := ⟨B.cut,L.ordinals _ L.above⟩
  let _ : Nonempty U := ⟨a⟩
  let r := fun x y : U => B.s x.val y.val
  let _ := Core.interpret r
  have D : Diagram r B.s (fun x y => x.val = y) := by
    constructor
    · rintro x _ y _ rfl rfl
      exact Subtype.ext_iff
    · rintro x _ y _ rfl rfl
      rfl
    · exact fun _ x _ => ⟨_,rfl⟩
    · rintro x _ rfl y hy
      exact ⟨⟨y,tr _ x.property y hy⟩,rfl⟩
  have projIn (j : Fin 2) : ∃ f : U, ∀ t : Fin 2 → B.K, ∀ y : U,
      ∀ z : U, z.val = ground (B.small.pair (t 0) (t 1)) →
        (Core.graphValue r f z y ↔ y.val = ground (t j)) := by
    obtain ⟨f,hf⟩ := proj H j
    have hv : Within f V := by
      intro x
      obtain ⟨i,k,rfl⟩ := B.small.onto x
      rw [show value f (B.small.pair i k) = ground (![i,k] j) from hf ![i,k]]
      exact tr _ a.property _ (B.identify _).property
    let g : U := ⟨f.val,L.bound H f hv⟩
    refine ⟨g,?_⟩
    intro t y z hz
    let x := B.small.pair (t 0) (t 1)
    have v := readVal f x
    rw [show value f x = _ from hf t,← hz] at v
    constructor
    · intro h
      obtain ⟨_,_,rfl,rfl,w⟩ := D.val (show g.val = f.val from rfl) h
      exact (f.property.1.2 _ (show B.s z.val B.cut by rw [hz]; exact (B.identify _).property)).unique w v
    · intro h
      obtain ⟨j,k,u,w,m⟩ := D.rev.val (g := g) (f := f.val) rfl v
      have e : j = z := Subtype.ext u
      have o : k = y := Subtype.ext ((show k.val = _ from w).trans h.symm)
      rwa [e,o] at m
  obtain ⟨f,hf⟩ := projIn 0
  obtain ⟨g,hg⟩ := projIn 1
  let idx := fun x : Below r a => (⟨x.val.val,x.property⟩ : Below B.s B.cut)
  have onto : Function.Surjective idx :=
    fun x => ⟨⟨⟨x.val,tr _ a.property _ x.property⟩,x.property⟩,rfl⟩
  have link (x y z : Below r a) :
      entry r projections f g x.val y.val z.val ↔ B.ground.pair (idx x) (idx y) = idx z := by
    obtain ⟨k,hk⟩ := B.identify.surjective (idx z)
    obtain ⟨i,j,rfl⟩ := B.small.onto k
    have hz : z.val.val = ground (B.small.pair i j) := congrArg Subtype.val hk.symm
    unfold entry projections Core.truth
    rw [Formula.realize_inf,evalReal,evalReal]
    change Core.graphValue r f z.val x.val ∧ Core.graphValue r g z.val y.val ↔ _
    rw [hf ![i,j] _ _ hz,hg ![i,j] _ _ hz,← hk,B.samePair]
    constructor
    · rintro ⟨h,k⟩
      exact congrArg₂ B.ground.pair (Subtype.ext h) (Subtype.ext k)
    · intro h
      obtain ⟨u,v⟩ := B.ground.inj _ _ _ _ h
      exact ⟨congrArg Subtype.val u,congrArg Subtype.val v⟩
  apply (projectionsReal r (fun _ => a)).mpr
  refine ⟨f,g,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz⟩ := onto (B.ground.pair (idx ⟨x,hx⟩) (idx ⟨y,hy⟩))
    exact ⟨_,z.property,(link ⟨x,hx⟩ ⟨y,hy⟩ z).mpr hz.symm⟩
  · intro z hz
    obtain ⟨x,y,h⟩ := B.ground.onto (idx ⟨z,hz⟩)
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact ⟨_,x.property,_,y.property,(link x y ⟨z,hz⟩).mpr h⟩
  · intro x hx y hy z hz i hi j hj w hw h k
    have e := B.ground.order (idx ⟨x,hx⟩) (idx ⟨y,hy⟩) (idx ⟨i,hi⟩) (idx ⟨j,hj⟩)
    rw [(link ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩).mp h,(link ⟨i,hi⟩ ⟨j,hj⟩ ⟨w,hw⟩).mp k] at e
    exact e.trans (before x y i j).symm

end SegmentTruth

open SegmentTruth in
theorem fragment : fragmentExpected.{u,v,t,l} := by
  intro M Q _ B N P C Z H β V ord L tr a i eq el wf
  let _ : Nonempty P := ⟨C.cut⟩
  let _ : Nonempty (Below B.s V) := ⟨a⟩
  let U := Below B.s V
  let r := fun x y : U => B.s x.val y.val
  have trans : Trans B.s V := by
    intro x hx y hy
    obtain ⟨j,hj⟩ := (L.cover x).mp hx
    exact (L.cover y).mpr ⟨j,tr j x hj y hy⟩
  have sep (n) (p : Form (Option (Fin n))) :
      Core.satisfies r (Core.separation p) default := by
    apply (separationSemantics r p).mpr
    intro x v
    let guard : Form (Option (Option (Fin (n+1)))) := Core.mem none (some (some 0))
    let w : Fin (n+1) → Q := Fin.cons V (Subtype.val ∘ v)
    obtain ⟨b,hb,_⟩ := exactSubset _ Z (Core.translate guard (Option.map Fin.succ) p) w x.val
    have bv := (room (B := B) ord L tr).1 _ b x.property (fun y hy => ((hb y).mp hy).1)
    refine ⟨⟨b,bv⟩,?_⟩
    intro y
    refine (hb y.val).trans (and_congr_right' ?_)
    symm
    exact interpretation B.s {z | B.s z V} guard (Option.map Fin.succ) p
      (fun j => j.elim y v) (fun j => j.elim y.val w)
      (by rintro (_|k); · rfl
          simp [w]) (fun _ => Iff.rfl)
  have sep' (n) (p : Form (Option (Fin n))) :
      Core.satisfies C.s (Core.separation p) default := by
    apply (elementaryFinite el (Core.separation p) default).mpr
    rw [Subsingleton.elim (i ∘ default : Empty → U) default]
    exact sep n p
  have inst : Instances C.s C.cut := reflectInstances el _ (by
    rw [eq]
    exact regular H β V L tr)
  refine ⟨ofProjections wf inst sep' ?_,inst,sep'⟩
  apply (el projectionsExist (fun _ => C.cut)).mpr
  change Core.truth r projectionsExist (fun _ => i C.cut)
  rw [eq]
  exact segProj H L trans


theorem step : stepExpected.{u,v,w} := by
  intro M Q B F E g h k R D hc hi H K V W T U seg ρ wf c j con im
  have uses : Uses E F := by
    intro X Y eq
    obtain ⟨x,d,u,v,t⟩ := h.1 X
    obtain ⟨Y',u',v'⟩ := graphEntry k t
    have e : Y = Y' := Subtype.ext (eq.symm.trans (Set.ext fun a =>
      (u.2 a).symm.trans (u'.2 a)))
    subst Y'
    exact Set.ext fun a => (v.2 a).symm.trans (v'.2 a)
  choose d hd using constant K
  let δ := fun _ : Rep (supplier B) => (0 : Ordinal.{u})
  let l := fun y => name E δ (d y,⟨B.κ,B.lt⟩)
  have hl (y a) : l y = name E δ (d y,a) := by
    unfold l
    rw [same K,eqIff K]
    exact (bigTrue E).mono fun w _ => (hd y _).trans (hd y _).symm
  obtain ⟨S,_,hs,_⟩ := ranks uses D hc hi H K ρ δ c d j l con im hd hl
  exact ⟨⟨R,S,by rw [hs]; exact fun _ => rfl,H,K,V,W,T,U,seg,c,j,con,im,wf⟩,rfl,rfl,rfl,rfl⟩

section
open Core Core.ClassRec
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
private def characterizes (p : TupleForm 2) : TupleForm 2 :=
  Core.univ (Core.univ ((Formula.relabel ![some none,none] p).imp
    ((Core.mem (some none) (some (some 1))).iff (Core.mem none (some (some 0))))))

private theorem charReal {Q : Type v} [Nonempty Q] (s : Q → Q → Prop) (p : TupleForm 2)
    (v : Fin 2 → Q) : Core.truth s (characterizes p) v ↔
      ∀ x y, rankTest s p x y → (s x (v 1) ↔ s y (v 0)) := by
  let _ := Core.interpret s
  simp only [Core.truth,characterizes,univClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_relabel,OrdCode.memR,Option.elim]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr_left
  unfold rankTest Core.truth
  apply iff_of_eq
  congr 1
  funext j
  exact Fin.cases rfl (fun l => by rw [Subsingleton.elim l 0]; rfl) j

theorem rankFormulas : rankFormulasExpected.{u,v,w} := by
  intro r q
  let p := HierarchyProof.closedApp r (0 : Fin 2) 1
  refine ⟨p,?_⟩
  intro M Q _ B H
  have test (x y : Q) : rankTest B.s p x y ↔ instanceRel B.s r Fin.elim0 x y :=
    HierarchyProof.closedReal r 0 1 ![x,y]
  have char (a V) (h : instanceRel B.s q Fin.elim0 a V) (x y) (t : rankTest B.s p x y) :=
    (H.2.2.2.1 a V h).2.2.2.2.2 x y ((test x y).mp t)
  refine ⟨test,fun a V h x y t => (char a V h x y t).mpr,?_⟩
  intro F ρ j el a V h
  let _ : Nonempty (Ult F ρ) := ⟨j B.cut⟩
  let v := ![a,V]
  exact ⟨(HierarchyProof.closedReal q 0 1 (j ∘ v)).mp
    ((el (HierarchyProof.closedApp q 0 1) v).mp ((HierarchyProof.closedReal q 0 1 v).mpr h)),
    (charReal _ p (j ∘ v)).mp ((el _ v).mp ((charReal _ p v).mpr (char a V h)))⟩
end

section
open Core Core.ClassRec
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private levelContains from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private HierarchyProof.successorOrd HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem hierarchy : hierarchyExpected.{u,v} := by
  intro M Q _ B z ac β o initial ho sub reg lt r q H V hv
  have Z : modelsZF B.s := z
  have ord := initial.1
  have lim := infiniteInitialLimit _ Z β o initial ho sub
  let W := instanceRel B.s q (Fin.elim0 : Fin 0 → Q)
  let p : Form (Option (Fin 0)) := Core.exist
    (HierarchyProof.closedApp q (some none) none ⊓
      Core.bex (some none) (Core.mem none (some none)).not)
  obtain ⟨bad,hbad⟩ := (exactSubset _ Z p Fin.elim0 β).exists
  have badIff (x) : B.s x bad ↔ B.s x β ∧ ∃ A, W x A ∧ ∃ y, B.s y x ∧ ¬ B.s y A := by
    let _ := Core.interpret B.s
    rw [hbad]
    simp only [p,Core.bex,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,
      HierarchyProof.closedReal,OrdCode.memR,Option.elim,W]
  have contains (x X) (hx : B.s x β) (hX : W x X) : setIncl B.s x X := by
    intro y hy
    by_contra no
    obtain ⟨a,ha,min⟩ := ord.2.1 bad (fun i hi => ((badIff _).mp hi).1)
      ⟨x,(badIff x).mpr ⟨hx,X,hX,y,hy,no⟩⟩
    obtain ⟨ha',A,hA,b,hb,h⟩ := (badIff a).mp ha
    apply h
    refine levelContains Z H hA ?_ b hb
    intro j J hj hJ u hu
    by_contra miss
    exact min j ((badIff j).mpr ⟨ord.1 _ ha' _ hj,J,hJ,u,hu,miss⟩) hj
  let I := Below B.s β
  have ex (i : I) := H.2.2.1 _ (ordMember ord i.property)
  let stage := fun i : I => (ex i).choose
  have stageEq (i : I) : W i.val (stage i) := (ex i).choose_spec.1
  obtain ⟨table,_,lookup⟩ := (exactGraph _ Z q Fin.elim0 β
    (fun i hi => H.2.2.1 i (ordMember ord hi))).exists
  have tr (i) : Trans B.s (stage i) := (H.2.2.2.1 _ _ (stageEq i)).1
  refine ⟨⟨stage,table,?_,?_,levelContains Z H hv contains,lt,?_,?_,?_,?_⟩,tr,stageEq⟩
  · intro i y
    rw [lookup]
    exact ⟨fun h => (ex i).unique h.2 (stageEq i),fun e => ⟨i.property,e.symm ▸ stageEq i⟩⟩
  · intro x
    rw [(H.2.2.2.1 β _ hv).2.2.2.1 lim]
    constructor
    · rintro ⟨a,ha,A,hA,t⟩
      let i : I := ⟨a,ha⟩
      exact ⟨i,(ex i).unique hA (stageEq i) ▸ t⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.property,_,stageEq i,hi⟩
  · intro i hi
    exact fun x hx => contains _ _ i.property (stageEq i) x ((ordMember ord i.property).1 _ hi x hx)
  · intro i j hij
    exact (H.2.2.2.1 _ _ (stageEq i)).2.2.2.2.1 _ _ (stageEq j) hij
  · intro i
    obtain ⟨a,oa,ha⟩ := HierarchyProof.successorOrd Z (ordMember ord i.property)
    have ab : B.s a β := by
      have incl : setIncl B.s a β := by
        intro x hx
        rcases (ha x).mp hx with h|h
        · exact ord.1 _ i.property _ h
        · exact h.symm ▸ i.property
      rcases (ordinalComparison _ Z a β oa ord).2.2.2.1.mp incl with h|h
      · exact h
      · exact (lim.2 ⟨_,h ▸ ha⟩).elim
    let j : I := ⟨a,ab⟩
    exact ⟨j,fun x hx => ((H.2.2.2.1 _ _ (stageEq i)).2.2.1 _ _ (stageEq j) ha x).mpr hx⟩
  · intro f hf
    obtain ⟨b,hb,into⟩ := shortSequenceBound _ Z ac β o initial ho sub reg B.cut f.val lt f.property
      (by
        intro i y hy
        obtain ⟨j,rfl⟩ := groundOnto B 0 i ((f.property.1.1 i).mpr ⟨_,hy⟩)
        rw [← (f.property.1.2 _ (B.identify _).property).unique (readVal f _) hy]
        exact hf _)
    have w (x) := into _ _ (readVal f x)
    rcases ord.2.2.2.1 B.cut lt b hb with he|h|h
    · obtain ⟨d,hd,hbd⟩ := higher ord lim hb
      exact ⟨⟨d,hd⟩,he.symm ▸ hbd,fun x => (ordMember ord hd).1 _ hbd _ (w x)⟩
    · exact ⟨⟨b,hb⟩,h,w⟩
    · obtain ⟨d,hd,hcd⟩ := higher ord lim lt
      exact ⟨⟨d,hd⟩,hcd,fun x => (ordMember ord hd).1 _ hcd _ ((ordMember ord lt).1 _ h _ (w x))⟩
end

theorem support : supportExpected.{u,v,t,l} := by
  intro M Q _ B N P C Z H β V ord L tr a i eq el wf
  let _ : Nonempty N := ⟨C.κ⟩
  let _ : Nonempty (Below B.s V) := ⟨a⟩
  let r := fun x y : Below B.s V => B.s x.val y.val
  obtain ⟨frag,_,sep⟩ := fragment (C := supplier C) Z H β V ord L tr i eq el wf
  refine ⟨supportOfAxioms ?_ sep,frag⟩
  apply (elementaryFinite el Core.pairingAx default).mpr
  rw [Subsingleton.elim (i ∘ default : Empty → Below B.s V) default]
  apply (pairingSemantics r).mpr
  intro x y
  obtain ⟨p,hp⟩ := (pairingSemantics B.s).mp (Z _ (by simp [Core.ZF])) x.val y.val
  obtain ⟨j,hj⟩ := (L.cover _).mp x.property
  obtain ⟨k,hk⟩ := (L.cover _).mp y.property
  have o := (ordinalRealize B.s (fun _ => β) ()).2.1.mp ord
  obtain ⟨l,u,v⟩ : ∃ l, B.s x.val (L.stage l) ∧ B.s y.val (L.stage l) := by
    rcases o.2.2.2.1 _ j.property _ k.property with e|e|e
    · obtain rfl := Subtype.ext e
      exact ⟨j,hj,hk⟩
    · exact ⟨k,L.mono j k e _ hj,hk⟩
    · exact ⟨j,hj,L.mono k j e _ hk⟩
  obtain ⟨m,hm⟩ := L.power l
  have pv : B.s p V := (L.cover p).mpr ⟨m,hm p (by
    intro z hz
    rcases (hp z).mp hz with rfl|rfl
    · exact u
    · exact v)⟩
  refine ⟨⟨p,pv⟩,fun z => ?_⟩
  exact (hp z.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

section
open Core Core.ClassRec
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
private theorem stageSubset {M : Type u} [Nonempty M] {s R V : M → M → Prop}
    (Z : modelsZF s) (H : Core.hierarchy s R V) {a b A T : M}
    (ha : V a A) (hb : V b T) (lt : s a b) (x : M) (hx : Sub s x A) : s x T := by
  have ob := H.2.1 _ _ hb
  obtain ⟨d,od,h⟩ := HierarchyProof.successorOrd Z (H.2.1 _ _ ha)
  obtain ⟨D,hD,_⟩ := H.2.2.1 d od
  have ad := ((H.2.2.2.1 a A ha).2.2.1 d D hD h x).mpr hx
  have sub : setIncl s d b := by
    intro y hy
    rcases (h y).mp hy with u|rfl
    · exact ob.1 a lt y u
    · exact lt
  rcases (ordinalComparison _ Z _ _ od ob).2.2.2.1.mp sub with u|rfl
  · exact (H.2.2.2.1 d D hD).2.2.2.2.1 b T hb u x ad
  · exact (H.2.2.1 _ od).unique hD hb ▸ ad

theorem levels : levelsExpected.{u,v} := by
  intro M Q _ B Z r q H K hk
  have ok := H.2.1 _ _ hk
  obtain ⟨f,hf,vals⟩ := (exactGraph _ Z q Fin.elim0 B.cut
    (fun j hj => H.2.2.1 _ (ordMember ok hj))).exists
  have main : ∀ a, B.s a B.cut → ∀ A, graphValue B.s f a A →
      ∀ x, Sub B.s x A → B.s x K ∧
        ∀ b, B.s b B.cut → B.s a b → ∀ T, graphValue B.s f b T → B.s x T := by
    intro a ha A hA x hx
    have u := ((vals a A).mp hA).2
    exact ⟨stageSubset Z H u hk ha x hx,fun b _ h T hT =>
      stageSubset Z H u ((vals b T).mp hT).2 h x hx⟩
  refine ⟨⟨f,hf,main⟩,?_⟩
  intro fr β V L tr hK
  have trans : Trans B.s V := by
    intro x hx y hy
    obtain ⟨j,hj⟩ := (L.cover x).mp hx
    exact (L.cover y).mpr ⟨j,tr j x hj y hy⟩
  let U := Below B.s V
  let s := fun x y : U => B.s x.val y.val
  have D : Diagram s B.s (fun x y => x.val = y) := by
    constructor
    · rintro x _ y _ rfl rfl
      exact Subtype.ext_iff
    · rintro x _ y _ rfl rfl
      rfl
    · exact fun _ x _ => ⟨_,rfl⟩
    · rintro x _ rfl y hy
      exact ⟨⟨y,trans _ x.property y hy⟩,rfl⟩
  let F : Fn B := ⟨f,hf⟩
  have fv := L.bound fr F (by
    intro i
    have u := (vals _ _).mp (readVal F i)
    exact trans K hK _ (levelMem Z H u.2 hk u.1))
  let g : U := ⟨f,fv⟩
  have up (x y : U) (h : graphValue s g x y) : graphValue B.s f x.val y.val := by
    obtain ⟨_,_,rfl,rfl,t⟩ := D.val (show g.val = f from rfl) h
    exact t
  refine ⟨g,D.rev.graph (f := f) (x := B.cut) rfl rfl hf,?_⟩
  intro a ha A hA x hx
  have u := main a.val ha _ (up a A hA) x.val
    (fun y hy => hx ⟨y,trans _ x.property _ hy⟩ hy)
  exact ⟨u.1,fun b hb h T hT => u.2 b.val hb h T.val (up b T hT)⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "up4" x:max => some (some (some (some x)))

private def levelsF : TupleForm 2 :=
  Core.exist (Core.functionGraph v0 (some 0) ⊓
    Core.ball (some 0) (Core.univ ((Core.eval v2 v1 v0).imp
      (Core.univ ((Core.ball v0 (Core.mem v0 v2)).imp
        (Core.mem v0 (up4 1) ⊓ Core.ball (up4 0) ((Core.mem v3 v0).imp
          (Core.univ ((Core.eval v5 v1 v0).imp (Core.mem v2 v0))))))))))

private theorem levelsReal {Q : Type v} [Nonempty Q] (s : Q → Q → Prop) (v : Fin 2 → Q) :
    Core.truth s levelsF v ↔ Levels s (v 0) (v 1) := by
  let _ := Core.interpret s
  simp only [Core.truth,levelsF,Levels,DomainCopy.Sub,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,evalReal,fnReal,OrdCode.memR,Option.elim]

theorem moveLevels : moveLevelsExpected.{u,t} := by
  intro M N _ _ s t i el a V
  exact (levelsReal s ![a,V]).symm.trans ((el levelsF ![a,V]).trans
    (levelsReal t (i ∘ ![a,V])))

theorem below : belowExpected.{v} := by
  intro X s wf κ V H tr
  let := wf
  obtain ⟨f,hf,h⟩ := H
  have prev (y z) (lt : WellFounded.rank s y < WellFounded.rank s z) :
      ∃ a, s a z ∧ WellFounded.rank s y ≤ WellFounded.rank s a := by
    rw [WellFounded.rank_eq s z,Ordinal.lt_iSup_iff] at lt
    obtain ⟨a,ha⟩ := lt
    exact ⟨_,a.property,Order.lt_succ_iff.mp ha⟩
  have aux (x) : ∀ a, s a κ → WellFounded.rank s x ≤ WellFounded.rank s a →
      ∀ A, graphValue s f a A → Sub s x A := by
    induction x using wf.induction with
    | h x ih =>
      intro a ha le A hA y hy
      obtain ⟨b,hb,l⟩ := prev y a ((WellFounded.rank_lt_of_rel hy).trans_le le)
      have bk := tr _ ha _ hb
      obtain ⟨T,hT⟩ := (hf.1.2 b bk).exists
      exact (h b bk T hT y (ih y hy b bk l T hT)).2 a ha hb A hA
  intro x hx
  obtain ⟨a,ha,le⟩ := prev x κ hx
  obtain ⟨A,hA⟩ := (hf.1.2 a ha).exists
  exact (h a ha A hA x (aux x a ha le A hA)).1

private def powerF : TupleForm 2 :=
  Core.univ ((Core.ball v0 (Core.mem v0 (some (some 0)))).imp (Core.mem v0 (some 1)))

private theorem powerReal {Q : Type v} [Nonempty Q] (s : Q → Q → Prop) (v : Fin 2 → Q) :
    Core.truth s powerF v ↔ ∀ x, DomainCopy.Sub s x (v 0) → s x (v 1) := by
  let _ := Core.interpret s
  simp only [Core.truth,powerF,DomainCopy.Sub,Core.ball,univClause,Formula.realize_imp,
    OrdCode.memR,Option.elim]

theorem through : throughExpected.{v,w} := by
  intro Q X _ _ s t j el κ V W H power tr wf
  let _ := wf
  intro x hx
  apply (powerReal t (j ∘ ![V,W])).mp ((el powerF ![V,W]).mp
    ((powerReal s ![V,W]).mpr power)) x
  exact fun y hy => below wf ((moveLevels el _ _).mp H) tr y
    ((WellFounded.rank_lt_of_rel hy).trans_le hx)
end

theorem copyCut : copyCutExpected.{u,v,t,w,z,l,m} := by
  intro M Q N P U B C π σ S F E ρ G I δ D D' g h h' level agree ext t i c i' c' L L' f a k hf ha hk src levels' inj
  have agr := copy S D D' h h' level agree ext L L' f a k hf ha hk src
  obtain ⟨b,hb,hb',le,_⟩ := cut D (σ := σ) (i' := i') (c' := c') (k := k) L inj agr
  let _ := D.wf
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ : Nonempty (Ult F ρ) := ⟨D.j B.cut⟩
  have el : SetTheory.elementary B.s (edge F ρ) D.j := by
    obtain ⟨c₀,j₀,hc,hj,elem,_⟩ := (laws D.groundFragment F ρ).embedding
    have eq : D.j = j₀ := by
      funext x
      let a₀ : B.Lg := ⟨B.κ,B.lt⟩
      rw [D.image x a₀,hj x a₀,same D.groundFragment,eqIff D.groundFragment]
      exact (bigTrue F).mono fun w _ => (D.constant x _).trans (hc x _).symm
    rw [eq]
    exact @elem
  obtain ⟨_,seed⟩ := SeedOrdinal.seeds D.groundFragment F ρ D.c D.j D.constant D.image
  have tr := SeedOrdinal.transitive seed.height.1
  refine ⟨b,hb,hb',le,fun x hx => agr x ?_⟩
  apply through el _ _ _ levels' (D.left.power 0) tr D.wf x
  rcases le with rfl|lt
  · exact hx.le
  · exact (hx.trans (WellFounded.rank_lt_of_rel lt)).le
end PC2D1.FND06.CopyCut
