import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SeedOrdinal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ExtenderTruth

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w
namespace PC2D1.FND06.SeedOrdinal
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}
variable (H : Fragment B) (E : Short B) (rank : Rep B → Ordinal.{w})

theorem transferTest {n A D} (m : B.Maps E.image n A D) (a : Fin n → B.Lg) :
    Big E (fun w => A (w ∘ a)) ↔ D a := by
  rw [← testIff (E := E) m]
  exact ⟨fun ⟨_,h,d⟩ => m.unique h ▸ d,fun d => ⟨_,m,d⟩⟩

theorem transitive {r : Q → Q → Prop} {q : Q} (h : IsOrdinal r q) : Core.transSet r q := by
  letI : Nonempty Q := ⟨q⟩
  exact ((ordinalRealize r (fun _ => q) ()).2.1.mp h).1

include H in
theorem identityFn : ∃ I : Fn B, ∀ i, value I i = ground i := by
  let p : Form (Option (Fin 1 ⊕ Unit)) := Core.eq none (some (.inl 0))
  obtain ⟨_,f,hf,h⟩ := H.select (n := 0) p (fun _ => B.cut) (fun t => ⟨ground (t 0),rfl⟩)
  refine ⟨⟨f,hf⟩,fun i => ?_⟩
  obtain ⟨y,_,hy,e⟩ := h (fun _ => i)
  exact ((hf.1.2 _ (B.identify i).property).unique (readVal ⟨f,hf⟩ i) hy).trans
    (show y = ground i from e)

variable (I : Fn B) (hi : ∀ i, value I i = ground i)
include H hi
theorem predecessors (b : B.Lg) (x : Ult E rank) :
    edge E rank x (name E rank (I,b)) ↔
    ∃ a, lower (B := B) a b ∧ x = name E rank (I,a) := by
  constructor
  · rintro h
    obtain ⟨_,⟨f,a⟩,rfl⟩ := x
    change edge E rank (name E rank (f,a)) _ at h
    rw [member H,memIff H] at h
    obtain ⟨D,m⟩ := mapsFormula H E (n := 2) ![0,2] (Core.eq (0 : Fin 2) 1) ![f,I]
    change B.Maps E.image 3 (fun t => value f (t 0) = value I (t 2)) D at m
    have p := E.laws.bounded m 1
    have d := (transferTest E p ![a,b]).mp (h.mono (by
      intro w hw
      change B.s (value f (w a)) (value I (w b)) at hw
      rw [hi] at hw
      have hv := transitive B.ground.ord _ (B.identify (w b)).property _ hw
      let z := B.identify.symm ⟨value f (w a),hv⟩
      have ez : ground z = value f (w a) := congrArg Subtype.val (B.identify.apply_symm_apply _)
      refine ⟨z,(B.sameOrder z (w b)).mp ?_,?_⟩
      · change B.s (ground z) _
        rwa [ez]
      · simp [Fin.snoc, hi, ez, Function.comp_def]))
    obtain ⟨z,hz,hd⟩ := d
    refine ⟨z,hz,(same H E rank _ _).mpr ((eqIff H E _ _).mpr ?_)⟩
    exact ((transferTest E m _).mpr hd).mono (by
      intro w hw
      change value f (w _) = value I (w _) at hw
      simpa [Fin.snoc,atWorld] using hw)
  · rintro ⟨a,ha,rfl⟩
    rw [member H,memIff H]
    exact ((transferTest E E.laws.order ![a,b]).mpr ha).mono fun w hw => by
      change B.s (value I (w a)) (value I (w b))
      rw [hi,hi]
      exact (B.sameOrder _ _).mpr hw

theorem accSeed (b : B.Lg) :
    Acc (edge E rank) (name E rank (I,b)) ↔ Acc (lower (B := B)) b := by
  have P := predecessors H E rank I hi
  constructor
  · suffices ∀ x, Acc (edge E rank) x → ∀ a, x = name E rank (I,a) →
        Acc (lower (B := B)) a from fun h => this _ h b rfl
    intro x h
    induction h with
    | intro x _ ih =>
      rintro a rfl
      exact .intro _ fun z hz => ih _ ((P a _).mpr ⟨z,hz,rfl⟩) z rfl
  · intro h
    induction h with
    | intro x _ ih =>
      refine .intro _ fun z hz => ?_
      obtain ⟨a,ha,rfl⟩ := (P x _).mp hz
      exact ih a ha

theorem collapseSeed (c : Ult E rank → M)
    (ext : ∀ x y, (∀ z, B.r z x ↔ B.r z y) → x = y)
    (eqn : ∀ x, Acc (edge E rank) x → ∀ z, B.r z (c x) ↔ ∃ y, edge E rank y x ∧ c y = z)
    (b : B.Lg) (hb : Acc (lower (B := B)) b) : c (name E rank (I,b)) = b.val := by
  induction hb with
  | intro b h ih =>
    apply ext
    intro z
    rw [eqn _ ((accSeed H E rank I hi b).mpr (.intro _ h))]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (predecessors H E rank I hi b _).mp hy
      rw [ih a ha]
      exact ha
    · intro hz
      let a : B.Lg := ⟨z,transitive B.large.ord _ b.property _ hz⟩
      exact ⟨_,(predecessors H E rank I hi b _).mpr ⟨a,hz,rfl⟩,ih a hz⟩

variable (c : Q → Fn B) (j : Q → Ult E rank)
    (hc : ∀ q i, value (c q) i = q) (hj : ∀ q a, j q = name E rank (c q,a))
include hc hj

theorem evalSeed (f : Fn B) (b : B.Lg) (y : Ult E rank) :
    Core.graphValue (edge E rank) (j f.val) (name E rank (I,b)) y ↔
      y = name E rank (f,b) := by
  obtain ⟨_,x,rfl⟩ := y
  change Core.graphValue _ _ _ (name E rank x) ↔ name E rank x = _
  rw [hj _ b,same H,eqIff H]
  let t : Fin 3 → Rep B := ![(c f.val,b),(I,b),x]
  have h := truthBig H E rank (Core.eval 0 1 2) t
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ : Nonempty (Ult E rank) := ⟨name E rank x⟩
  refine (evalReal (edge E rank) 0 1 2 (name E rank ∘ t)).symm.trans (h.trans ?_)
  have aux (w : World B) : Core.truth B.s (Core.eval 0 1 2) (vals t w) ↔
      atWorld x w = atWorld (f,b) w := by
    refine (evalReal B.s 0 1 2 (vals t w)).trans ?_
    change Core.graphValue B.s (value (c f.val) (w b)) (value I (w b)) (atWorld x w) ↔
      atWorld x w = value f (w b)
    rw [hc,hi]
    exact ⟨fun g => (f.property.1.2 _ (B.identify _).property).unique g (readVal _ _),
      fun g => g.symm ▸ readVal f (w b)⟩
  simp_rw [aux]

omit H hi hc hj in
theorem rangeTest (f : Fn B) (z : Q) :
    (∃ x y, Core.graphValue B.s f.val x y ∧ B.s z y) ↔
      ∃ i, B.s z (value f i) := by
  constructor
  · rintro ⟨x,y,h,hy⟩
    have hx := (f.property.1.1 x).mpr ⟨_,h⟩
    let i := B.identify.symm ⟨x,hx⟩
    have e : ground i = x := congrArg Subtype.val (B.identify.apply_symm_apply _)
    have hv := readVal f i
    rw [e] at hv
    exact ⟨i,(f.property.1.2 _ hx).unique h hv ▸ hy⟩
  · rintro ⟨i,h⟩
    exact ⟨_,_,readVal f i,h⟩

def inside : Form (Option (Fin 3)) :=
  Core.exist (Core.exist (Core.eval (some (some (some 1))) (some none) none ⊓
    Core.mem (some (some (some 0))) none))

def modify : Form (Option (Fin 3)) :=
  (inside.imp (Core.eq none (some 0))) ⊓ (inside.not.imp (Core.eq none (some 2)))

omit hi hj in
theorem truncateFn (f g : Fn B) (d : Q) :
    ∃ k : Fn B, (∀ i, value k i ∈ bound f d) ∧
      ∀ i, (∃ t, B.s (value g i) (value f t)) → value k i = value g i := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ := Core.interpret B.s
  let F : Fin 3 → Fn B := ![g,c f.val,c d]
  let p := decoded (fun _ : Fin 3 => (0 : Fin 1)) modify
  let R := fun (i : B.K) => ∃ t, B.s (value g i) (value f t)
  have aux (t : Fin 1 → B.K) (y : Q) :
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) (Subtype.val ∘ F))) ↔
        (R (t 0) → y = value g (t 0)) ∧ (¬ R (t 0) → y = d) := by
    unfold p
    rw [decodedReal]
    let s : Option (Fin 3) → Q := fun j => j.elim y (fun k => value (F k) (t 0))
    have e : Core.truth B.s inside s ↔ R (t 0) := by
      unfold Core.truth inside
      simp only [existClause,Formula.realize_inf,evalReal]
      change (∃ x z, Core.graphValue B.s (value (c f.val) (t 0)) x z ∧
        B.s (value g (t 0)) z) ↔ _
      rw [hc]
      exact rangeTest _ _
    change Core.truth B.s modify s ↔ _
    unfold Core.truth modify
    unfold Core.truth at e
    rw [Formula.realize_inf,Formula.realize_imp,Formula.realize_imp,Formula.realize_not,e]
    change (_ → y = value g (t 0)) ∧ (_ → y = value (c d) (t 0)) ↔ _
    rw [hc]
  obtain ⟨_,k,hk,h⟩ := H.select (n := 0) p (Subtype.val ∘ F) (by
    intro t
    by_cases r : R (t 0)
    · exact ⟨_,(aux t _).mpr ⟨fun _ => rfl,fun n => (n r).elim⟩⟩
    · exact ⟨d,(aux t d).mpr ⟨fun v => (r v).elim,fun _ => rfl⟩⟩)
  let K : Fn B := ⟨k,hk⟩
  have a (i : B.K) : (R i → value K i = value g i) ∧ (¬ R i → value K i = d) := by
    obtain ⟨y,_,hy,e⟩ := h (fun _ => i)
    rw [(hk.1.2 _ (B.identify i).property).unique (readVal K i) hy]
    exact (aux _ y).mp e
  refine ⟨K,fun i => ?_,fun i => (a i).1⟩
  by_cases h : R i
  · rw [(a i).1 h]
    exact Or.inr h
  exact Or.inl ((a i).2 h)

omit hi hj in
theorem restrictRep (f : Fn B) (b : B.Lg) (x : Ult E rank)
    (h : edge E rank x (name E rank (f,b))) (d : Q) :
    ∃ g : Fn B, ∃ a, x = name E rank (g,a) ∧ ∀ i, value g i ∈ bound f d := by
  obtain ⟨_,⟨g,a⟩,rfl⟩ := x
  obtain ⟨k,hk,he⟩ := truncateFn H c hc f g d
  have m := (memIff H E (g,a) (f,b)).mp ((member H E rank _ _).mp h)
  exact ⟨k,a,(same H E rank (g,a) (k,a)).mpr ((eqIff H E _ _).mpr
    (m.mono fun w hw => (he (w a) ⟨w b,hw⟩).symm)),hk⟩

omit hi hj in
theorem indexRep (f : Fn B) (b : B.Lg) (d : Q) :
    ∃ index : {x // edge E rank x (name E rank (f,b))} →
      (B.K → ↥(bound f d)) × B.Lg, Function.Injective index := by
  let S := {x // edge E rank x (name E rank (f,b))}
  choose g a h using fun x : S => restrictRep H E rank c hc f b x.val x.property d
  refine ⟨fun x => (fun i => ⟨_,(h x).2 i⟩,a x),?_⟩
  intro x y e
  have ea : a x = a y := congrArg Prod.snd e
  have eg (i : B.K) : value (g x) i = value (g y) i :=
    congrArg Subtype.val (congrFun (congrArg Prod.fst e) i)
  apply Subtype.ext
  rw [(h x).1,(h y).1,ea,same H,eqIff H]
  exact (bigTrue E).mono fun w _ => eg (w (a y))

theorem fixedSeed (i : B.K) : j (ground i) = name E rank (I,B.lift i) := by
  rw [hj _ (B.lift i),same H,eqIff H]
  obtain ⟨D,m⟩ := mapsFormula H E (n := 0) (fun _ : Fin 2 => 0)
    (Core.eq 0 1) ![c (ground i),I]
  change B.Maps E.image 1 (fun t => value (c (ground i)) (t 0) = value I (t 0)) D at m
  apply (transferTest E m (fun _ => B.lift i)).mpr
  obtain ⟨X,hx,hd⟩ := m
  apply (hd _).mpr
  apply (E.laws.membership X i).mpr
  exact (hx (fun _ => i)).mp ((hc _ i).trans (hi i).symm)

theorem traceSeed (X : B.Input) (q : Q) (hq : ∀ i, i ∈ X.val ↔ B.s (ground i) q)
    (b : B.Lg) : edge E rank (name E rank (I,b)) (j q) ↔ b ∈ E.image X := by
  rw [hj _ b,member H,memIff H]
  refine Iff.trans ?_ (transferTest E (E.maps_input X 0) (fun _ => b))
  have e (w : World B) : B.s (atWorld (I,b) w) (atWorld (c q,b) w) ↔ w b ∈ X.val := by
    change B.s (value I (w b)) (value (c q) (w b)) ↔ _
    rw [hi,hc,hq]
  simp_rw [e]
  rfl

omit H hi hc hj in
theorem seeds : expected.{u,v,w} := by
  intro M Q B H E rank c j hc hj
  obtain ⟨I,hi⟩ := identityFn H
  have ev := evalSeed H E rank I hi c j hc hj
  refine ⟨I,hi,fixedSeed H E rank I hi c j hc hj,?_,predecessors H E rank I hi,
    ⟨?_,?_⟩,accSeed H E rank I hi,collapseSeed H E rank I hi,
    fun X q hq n t => traceSeed H E rank I hi c j hc hj X q hq _,ev,?_,
    restrictRep H E rank c hc,indexRep H E rank c hc⟩
  · intro a b h
    have m := (eqIff H E (I,a) (I,b)).mp ((same H E rank _ _).mp h)
    apply (transferTest E E.laws.equality ![a,b]).mp
    exact m.mono fun w hw => by
      change value I (w a) = value I (w b) at hw
      rw [hi,hi] at hw
      exact B.identify.injective (Subtype.ext hw)
  · let b : B.Lg := ⟨B.κ,B.lt⟩
    rw [hj _ b]
    apply (truthBig H E rank (Core.ordinal ()) (fun _ => (c B.cut,b))).mpr
    apply (bigTrue E).mono
    intro w _
    have e : vals (fun _ : Unit => (c B.cut,b)) w = fun _ => B.cut :=
      funext fun _ => hc _ (w b)
    rw [e]
    exact B.ground.ord
  · intro b
    rw [hj _ b,member H,memIff H]
    apply (bigTrue E).mono
    intro w _
    change B.s (value I (w b)) (value (c B.cut) (w b))
    rw [hi,hc]
    exact (B.identify _).property
  · rintro ⟨_,⟨f,b⟩,rfl⟩
    exact ⟨f,b,(ev f b _).mpr rfl⟩
end
end PC2D1.FND06.SeedOrdinal

namespace PC2D1.FND06.SeedOrdinal
open Core Reflection ExtenderTruth.Codes
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
noncomputable section
variable {M : Type u} [Nonempty M] {B : Base M M}
    (U : UniverseBase B) (Z : modelsZF B.r) {E : Short B} {g : M} (G : Graph E g)

include U Z in
theorem boundedPairs (f : Fn B) (d : M) :
    ∃ A, ∀ k : Fn B, (∀ i, value k i ∈ bound f d) →
      ∀ a : B.Lg, ∀ p, pairCode (k,a) p → B.r p A := by
  obtain ⟨r,hr⟩ := (existsRange _ Z f.val).exists
  obtain ⟨t,ht⟩ := two Z d d
  obtain ⟨tt,htt⟩ := two Z t t
  obtain ⟨s,hs⟩ := two Z r tt
  obtain ⟨v,hv⟩ := unionSet Z s
  obtain ⟨b,hb⟩ := unionSet Z v
  obtain ⟨F,hF⟩ := (existsMaps _ Z B.κ b).exists
  obtain ⟨A,hA⟩ := (existsProduct _ Z F B.support).exists
  refine ⟨A,fun k hk a p hp => (hA p).mpr ⟨k.val,?_,a.val,a.property,hp⟩⟩
  have kf := (fnReal U _).mpr k.property
  refine (hF _).mpr ⟨kf,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy⟩ := kf.2 z hz
  refine ⟨x,hx,y,?_,hy⟩
  have e := (valReal U k ⟨x,hx⟩ y).mp ⟨z,hz,hy⟩
  have l : y ∈ bound f d := e ▸ hk ⟨x,hx⟩
  apply (hb y).mpr
  rcases l with rfl | ⟨i,hi⟩
  · exact ⟨_,(hv _).mpr ⟨tt,(hs _).mpr (.inr rfl),(htt _).mpr (.inl rfl)⟩, (ht _).mpr (.inl rfl)⟩
  · rw [U.rel] at hi
    exact ⟨_,(hv _).mpr ⟨r,(hs _).mpr (.inl rfl),(hr _).mpr
      ⟨_,(valReal U f i _).mpr rfl⟩⟩,hi⟩

def passes (B : Base M M) (h g f a k b : M) :=
  ∃ x d, graphValue B.r g x d ∧ hit B.r h a b d ∧
    ∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y z, graphValue B.r f i y ∧ graphValue B.r k j z ∧ B.r y z)

theorem passesD {α : Type} (B : Base M M) (h g : M) (f a k b : α) :
    D B.r (fun s => passes B h g (s f) (s a) (s k) (s b)) := by
  unfold passes hit
  repeat' first | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

variable {h : M} (hc : ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)

include U hc in
theorem inputMem (x : M) (X : B.Input) (hx : Names x X.val) (f k : Fn B) :
    (∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y z, graphValue B.r f.val i y ∧ graphValue B.r k.val j z ∧ B.r y z)) ↔
    ∀ t : Fin 2 → B.K, B.s (value f (t 0)) (value k (t 1)) ↔
      PreExtender.tuple B.small.pair 1 t ∈ X.val := by
  have ev (i j : B.K) :
      (∃ y z, graphValue B.r f.val i.val y ∧ graphValue B.r k.val j.val z ∧ B.r y z) ↔
        B.s (value f i) (value k j) := by simp [valReal U,U.rel]
  have eq (i j : B.K) : hit B.r h i.val j.val x ↔ B.small.pair i j ∈ X.val := by
    rw [← hx.2,B.restrictPair]
    exact hitReal hc (B.lift i) (B.lift j) x
  constructor
  · intro l t
    exact (ev _ _).symm.trans ((l _ (t 0).property _ (t 1).property).symm.trans (eq _ _))
  · intro l i hi j hj
    exact (eq ⟨i,hi⟩ ⟨j,hj⟩).trans ((l ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

include U Z hc G in
theorem passesReal (a b : Rep B) :
    passes B h g a.1.val a.2.val b.1.val b.2.val ↔ atom E B.s a b := by
  constructor
  · rintro ⟨x,d,⟨p,hp,he⟩,hd,l⟩
    obtain ⟨X,u,v,hu,hv,huv⟩ := G.2 p hp
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ he huv).mp rfl
    exact ⟨_,⟨X,(inputMem U hc x X hu a.1 b.1).mp l,fun _ => Iff.rfl⟩,
      (hv.2 _).mp ((hitReal hc a.2 b.2 d).mp hd)⟩
  · rintro ⟨D,⟨X,l,w⟩,ok⟩
    obtain ⟨x,d,hx,hd,e⟩ := G.1 X
    exact ⟨x,d,e,(hitReal hc a.2 b.2 d).mpr ((hd.2 _).mpr ((w _).mp ok)),
      (inputMem U hc x X hx a.1 b.1).mpr l⟩

include U Z G in
theorem filterPairs (b : Rep B) (A : M) :
    ∃ T, ∀ p, B.r p T ↔ B.r p A ∧ ∃ a : Rep B, pairCode a p ∧ atom E B.s a b := by
  obtain ⟨h,hc⟩ := coding (B := B) Z
  let P := fun p => ∃ f a, graphOn B.r f B.κ ∧ B.r a B.support ∧
    kuratowski B.r f a p ∧ passes B h g f a b.1.val b.2.val
  have d : D B.r (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.ex
    apply D.ex
    apply D.and
    · apply fnD
    apply D.and
    · apply memC
    apply D.and
    · apply pairD
    exact (passesD B h g (0 : Fin 4) 1 2 3).sub
      ![.inl (some none),.inl none,.inr b.1.val,.inr b.2.val]
  obtain ⟨_,φ,v,hφ⟩ := Reflection.one (P := P) d
  obtain ⟨T,hT⟩ := (exactSubset _ Z φ v A).exists
  refine ⟨T,fun p => ?_⟩
  rw [hT,hφ]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,a,hf,ha,hp,he⟩
    let x : Rep B := (⟨f,(fnReal U f).mp hf⟩,⟨a,ha⟩)
    exact ⟨x,hp,(passesReal U Z G hc x b).mp he⟩
  · rintro ⟨x,hp,he⟩
    exact ⟨_,_,(fnReal U _).mpr x.1.property,x.2.property,hp,(passesReal U Z G hc x b).mpr he⟩

theorem classSetLike : classSetLikeExpected.{u,w} := by
  intro M _ B U zfc E g G rank
  have Z : modelsZF B.r := fun σ h => zfc σ (.inr h)
  obtain ⟨fr,L⟩ := classUltrapower U zfc E g G
  obtain ⟨laws,codes⟩ := L rank
  refine ⟨codes,?_⟩
  rintro code graphs ⟨_,⟨f,b⟩,rfl⟩
  obtain ⟨c,j,hc,_⟩ := laws.embedding
  obtain ⟨A,hA⟩ := boundedPairs U Z f B.cut
  obtain ⟨T,hT⟩ := filterPairs U Z G (f,b) A
  obtain ⟨F,_,hF⟩ := graphs T (by
    intro p hp
    obtain ⟨x,hx,_⟩ := ((hT p).mp hp).2
    exact ⟨x,hx⟩)
  obtain ⟨S,hS⟩ := (existsRange _ Z F).exists
  refine ⟨S,fun z => ?_⟩
  rw [hS]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨ht,x,hx,rfl⟩ := (hF _ _).mp hp
    obtain ⟨y,hy,he⟩ := ((hT p).mp ht).2
    have e := pairInj Z hx hy
    subst y
    exact ⟨_,(laws.member x (f,b)).mpr he,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨k,a,rfl,hk⟩ := restrictRep fr E rank c hc f b x hx B.cut
    obtain ⟨p,hp⟩ := pairTotal Z (k,a)
    exact ⟨p,(hF _ _).mpr ⟨(hT _).mpr ⟨hA k hk a p hp,
      (k,a),hp,(laws.member _ (f,b)).mp hx⟩,(k,a),hp,rfl⟩⟩
end
end PC2D1.FND06.SeedOrdinal

namespace PC2D1.FND06.SeedOrdinal
open Core Reflection ExtenderTruth.Codes
open private two unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
noncomputable section
variable {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q}
    (P : Presentation B)
    (tr : ∀ q z, B.r z (P.enc q) ↔ ∃ y, B.s y q ∧ P.enc y = z)
    (Z : modelsZF B.r) {E : Short B} {g : M} (G : Graph E g)

include tr in
theorem encodePair {x y z : Q} (h : kuratowski B.s x y z) :
    kuratowski B.r (P.enc x) (P.enc y) (P.enc z) := by
  have liftTwo {a b c : Q} (l : twoSet B.s a b c) :
      twoSet B.r (P.enc a) (P.enc b) (P.enc c) := by
    intro t
    rw [tr]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rcases (l q).mp hq with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_,(l _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(l _).mpr (.inr rfl),rfl⟩
  obtain ⟨s,hs,p,hp,hz⟩ := h
  exact ⟨_,liftTwo hs,_,liftTwo hp,liftTwo hz⟩

include tr Z in
theorem ambientBound (f : Fn B) (d : Q) :
    ∃ A, ∀ k : Fn B, (∀ i, value k i ∈ bound f d) →
      ∀ a : B.Lg, ∀ p, ambientPair P (k,a) p → B.r p A := by
  obtain ⟨r,hr⟩ := (existsRange _ Z (P.enc f.val)).exists
  obtain ⟨t,ht⟩ := two Z (P.enc d) (P.enc d)
  obtain ⟨tt,htt⟩ := two Z t t
  obtain ⟨s,hs⟩ := two Z r tt
  obtain ⟨v,hv⟩ := unionSet Z s
  obtain ⟨b,hb⟩ := unionSet Z v
  obtain ⟨D,hD⟩ := (existsProduct _ Z (P.enc B.cut) b).exists
  obtain ⟨F,hF⟩ := power Z D
  obtain ⟨A,hA⟩ := (existsProduct _ Z F B.support).exists
  have mem {x y : Q} (h : B.s x y) : B.r (P.enc x) (P.enc y) :=
    (tr _ _).mpr ⟨_,h,rfl⟩
  refine ⟨A,fun k hk a p hp => (hA p).mpr ⟨_,(hF _).mpr ?_,a.val,a.property,hp⟩⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (tr _ _).mp hz
  obtain ⟨x,hx,y,hy⟩ := k.property.2 q hq
  refine (hD _).mpr ⟨_,mem hx,_,?_,encodePair P tr hy⟩
  have l : y ∈ bound f d := by
    obtain ⟨i,hi⟩ := B.identify.surjective ⟨x,hx⟩
    have e : ground i = x := congrArg Subtype.val hi
    have h := readVal k i
    rw [e] at h
    rw [← (k.property.1.2 x hx).unique h ⟨q,hq,hy⟩]
    exact hk i
  apply (hb _).mpr
  rcases l with rfl | ⟨i,hi⟩
  · exact ⟨_,(hv _).mpr ⟨tt,(hs _).mpr (.inr rfl),(htt _).mpr (.inl rfl)⟩, (ht _).mpr (.inl rfl)⟩
  · obtain ⟨p,hp,he⟩ := readVal f i
    exact ⟨_,(hv _).mpr ⟨r,(hs _).mpr (.inl rfl),(hr _).mpr
      ⟨_,_,mem hp,encodePair P tr he⟩⟩,mem hi⟩

def ambientPass (h g f a k b : M) :=
  ∃ x d, graphValue B.r g x d ∧ hit B.r h a b d ∧
    ∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y z, Ambient.ev P f i y ∧ Ambient.ev P k j z ∧ Ambient.rel P y z)

theorem ambientPassD {α : Type} (h g : M) (f a k b : α) :
    D B.r (fun s => ambientPass P h g (s f) (s a) (s k) (s b)) := by
  unfold ambientPass hit
  repeat' first | apply Ambient.evD | apply Ambient.relD | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

variable {h : M} (hc : ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)

include P hc in
theorem ambientInput (x : M) (X : B.Input) (hx : Names x X.val) (f k : Fn B) :
    (∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y z, Ambient.ev P (P.enc f.val) i y ∧ Ambient.ev P (P.enc k.val) j z ∧ Ambient.rel P y z)) ↔
    ∀ t : Fin 2 → B.K, B.s (value f (t 0)) (value k (t 1)) ↔
      PreExtender.tuple B.small.pair 1 t ∈ X.val := by
  have ev (i j : B.K) :
      (∃ y z, Ambient.ev P (P.enc f.val) i.val y ∧ Ambient.ev P (P.enc k.val) j.val z ∧ Ambient.rel P y z) ↔
        B.s (value f i) (value k j) := by simp [Ambient.evReal P,Ambient.relReal P]
  have eq (i j : B.K) : hit B.r h i.val j.val x ↔ B.small.pair i j ∈ X.val := by
    rw [← hx.2,B.restrictPair]
    exact hitReal hc (B.lift i) (B.lift j) x
  constructor
  · intro l t
    exact (ev _ _).symm.trans ((l _ (t 0).property _ (t 1).property).symm.trans (eq _ _))
  · intro l i hi j hj
    exact (eq ⟨i,hi⟩ ⟨j,hj⟩).trans ((l ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

include P Z hc G in
theorem ambientPassReal (a b : Rep B) :
    ambientPass P h g (P.enc a.1.val) a.2.val (P.enc b.1.val) b.2.val ↔ atom E B.s a b := by
  constructor
  · rintro ⟨x,d,⟨p,hp,he⟩,hd,l⟩
    obtain ⟨X,u,v,hu,hv,huv⟩ := G.2 p hp
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ he huv).mp rfl
    exact ⟨_,⟨X,(ambientInput P hc x X hu a.1 b.1).mp l,fun _ => Iff.rfl⟩,
      (hv.2 _).mp ((hitReal hc a.2 b.2 d).mp hd)⟩
  · rintro ⟨D,⟨X,l,w⟩,ok⟩
    obtain ⟨x,d,hx,hd,e⟩ := G.1 X
    exact ⟨x,d,e,(hitReal hc a.2 b.2 d).mpr ((hd.2 _).mpr ((w _).mp ok)),
      (ambientInput P hc x X hx a.1 b.1).mpr l⟩

include P Z G in
theorem ambientFilter (b : Rep B) (A : M) :
    ∃ T, ∀ p, B.r p T ↔ B.r p A ∧ ∃ a : Rep B, ambientPair P a p ∧ atom E B.s a b := by
  obtain ⟨h,hc⟩ := coding (B := B) Z
  let Pred := fun p => ∃ f a, Ambient.fn P f ∧ B.r a B.support ∧
    kuratowski B.r f a p ∧ ambientPass P h g f a (P.enc b.1.val) b.2.val
  have d : D B.r (fun s : Unit → M => Pred (s ())) := by
    unfold Pred
    apply D.ex
    apply D.ex
    apply D.and
    · apply Ambient.fnDef
    apply D.and
    · apply memC
    apply D.and
    · apply pairD
    exact (ambientPassD P h g (0 : Fin 4) 1 2 3).sub
      ![.inl (some none),.inl none,.inr (P.enc b.1.val),.inr b.2.val]
  obtain ⟨_,φ,v,hφ⟩ := Reflection.one (P := Pred) d
  obtain ⟨T,hT⟩ := (exactSubset _ Z φ v A).exists
  refine ⟨T,fun p => ?_⟩
  rw [hT,hφ]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,a,hf,ha,hp,he⟩
    obtain ⟨k,rfl⟩ := (Ambient.asFn P f).mp hf
    let x : Rep B := (k,⟨a,ha⟩)
    exact ⟨x,hp,(ambientPassReal P Z G hc x b).mp he⟩
  · rintro ⟨x,hp,he⟩
    exact ⟨_,_,(Ambient.fnReal P _).mpr x.1.property,x.2.property,hp,(ambientPassReal P Z G hc x b).mpr he⟩

theorem ambientSetLike : ambientSetLikeExpected.{u,v,w} := by
  intro M _ Q B P tr Z fr E g G rank
  obtain ⟨laws,codes⟩ := ambientUltrapower P Z fr E g G rank
  refine ⟨codes,?_⟩
  rintro code graphs ⟨_,⟨f,b⟩,rfl⟩
  obtain ⟨c,j,hc,_⟩ := laws.embedding
  obtain ⟨A,hA⟩ := ambientBound P tr Z f B.cut
  obtain ⟨T,hT⟩ := ambientFilter P Z G (f,b) A
  obtain ⟨F,_,hF⟩ := graphs T (by
    intro p hp
    obtain ⟨x,hx,_⟩ := ((hT p).mp hp).2
    exact ⟨x,hx⟩)
  obtain ⟨S,hS⟩ := (existsRange _ Z F).exists
  refine ⟨S,fun z => ?_⟩
  rw [hS]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨ht,x,hx,rfl⟩ := (hF _ _).mp hp
    obtain ⟨y,hy,he⟩ := ((hT p).mp ht).2
    have e := Ambient.pairInj P Z hx hy
    subst y
    exact ⟨_,(laws.member x (f,b)).mpr he,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨k,a,rfl,hk⟩ := restrictRep fr E rank c hc f b x hx B.cut
    obtain ⟨p,hp⟩ := Ambient.pairTotal P Z (k,a)
    exact ⟨p,(hF _ _).mpr ⟨(hT _).mpr ⟨hA k hk a p hp,
      (k,a),hp,(laws.member _ (f,b)).mp hx⟩,(k,a),hp,rfl⟩⟩
end
end PC2D1.FND06.SeedOrdinal
