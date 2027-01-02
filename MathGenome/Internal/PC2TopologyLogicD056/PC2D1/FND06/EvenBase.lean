import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenBase
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration DomainCopy EvenRound
open D01_09c2 ExtenderTruth ChangeBase.OrdCode
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private FiniteClosure.supplierColumn FiniteClosure.columns FiniteClosure.seedTest FiniteClosure.extractColumn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
universe u
set_option maxHeartbeats 1400000
noncomputable section
variable {M N Q : Type u} [Nonempty M] [Nonempty N] [Nonempty Q]
  {W : World M} {U : World N} {V : World Q} {p : N → M} {q : Q → M}

theorem normalize (e : Over W) : ChangeBase.supplier e.B = e.B := by
  rcases e with ⟨⟨r,s,k,t,d,lt,C,L,code,G,incl,J,ord,pair,res⟩,ar,gs,cut,id,E⟩
  change r = W.r at ar
  change s = W.r at gs
  change d = k at cut
  subst s r d
  have hJ : J = Equiv.refl _ := Equiv.ext fun i => Subtype.ext (id i)
  subst J
  have cg : C = G := by
    cases C
    cases G
    simp only [Equiv.refl_apply] at pair
    cases funext fun i => funext (pair i)
    rfl
  subst G
  rfl

theorem models {N : Type u} [Nonempty N] {U : World N} {j : M → N}
    (Z : SetTheory.models W.r Core.ZFC) (el : SetTheory.elementary W.r U.r j) :
    SetTheory.models U.r Core.ZFC := by
  intro σ h
  have m := (el (n := 0) (FirstOrder.Language.Formula.relabel Empty.elim σ) default)
  letI := Core.interpret W.r
  letI := Core.interpret U.r
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_relabel] at m
  have a := Z σ h
  unfold Core.satisfies at a ⊢
  rw [Subsingleton.elim (default ∘ Empty.elim : Empty → M) default,
    Subsingleton.elim ((j ∘ default) ∘ Empty.elim : Empty → N) default] at m
  exact m.mp a

theorem vm {S T : Iteration.Stage.{u}} {f : S.X → T.X} (v : View T S f) {x y} :
    T.r (f x) (f y) ↔ S.r x y :=
  (v.members y _).trans ⟨fun ⟨_,h,e⟩ => v.inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem diagram {S T Y : Iteration.Stage.{u}} {f : S.X → Y.X} {g : T.X → Y.X}
    (v : View Y S f) (w : View Y T g) : Diagram S.r T.r (fun x y => f x = g y) where
  eq := by
    intro x y a b h k
    rw [← v.inj.eq_iff,← w.inj.eq_iff,h,k]
  mem := by
    intro x y a b h k
    rw [← vm v,← vm w,h,k]
  left := by
    intro x y h a ha
    obtain ⟨b,_,e⟩ := (w.members y _).mp (h ▸ (vm v).mpr ha)
    exact ⟨b,e.symm⟩
  right := by
    intro x y h b hb
    obtain ⟨a,_,e⟩ := (v.members x _).mp (h.symm ▸ (vm w).mpr hb)
    exact ⟨a,e⟩

theorem vid : View (base W) (base W) id :=
  ⟨Function.injective_id,fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩

theorem vg {S : Iteration.Stage.{u}} {f : S.X → M} (v : View (base W) S f)
    {g i y} : graphValue W.r (f g) (f i) (f y) ↔ graphValue S.r g i y := by
  have d := diagram v vid
  constructor
  · intro h
    obtain ⟨a,b,u,t,k⟩ := d.rev.val (f := f g) (g := g) rfl h
    rwa [v.inj u,v.inj t] at k
  · intro h
    obtain ⟨a,b,u,t,k⟩ := d.val (f := g) (g := f g) rfl h
    exact (show f i = a from u).symm ▸ (show f y = b from t).symm ▸ k

open FiniteClosure.Local in
theorem levelForm {r t : N → N → Prop} (F : modelsZF U.r) (H : hierarchy U.r r t)
    {a A} (h : t a A) (z) :
    U.r z A ↔ ∃ j X, U.r j a ∧ t j X ∧ setIncl U.r z X := by
  obtain ⟨b,hb⟩ := (H.1.1 z).exists
  have R := H.1.2 _ _ hb
  rw [(H.2.2.2.1 _ _ h).2.2.2.2.2 _ _ hb]
  have sub {j X} (hx : t j X) : setIncl U.r z X ↔ setIncl U.r b j := by
    rw [(R.2.2.2 j (H.2.1 _ _ hx))]
    constructor
    · exact fun s i hi l hl => ((H.2.2.2.1 _ _ hx).2.2.2.2.2 i l hl).mp (s i hi)
    intro s i hi
    obtain ⟨l,hl⟩ := (H.1.1 i).exists
    exact ((H.2.2.2.1 _ _ hx).2.2.2.2.2 i l hl).mpr (s i hi l hl)
  constructor
  · intro hb'
    obtain ⟨X,hX⟩ := (H.2.2.1 b R.1).exists
    exact ⟨_,_,hb',hX,(sub hX).mpr fun _ => id⟩
  · rintro ⟨j,X,hj,hX,s⟩
    rcases (ordinalComparison _ F b j R.1 (H.2.1 _ _ hX)).2.2.2.1.mp ((sub hX).mp s) with l|e
    · exact (H.2.1 _ _ h).1 _ hj _ l
    · rwa [e]

open FiniteClosure FiniteClosure.Local
theorem smallCard (Z : SetTheory.models U.r Core.ZFC) {k a}
    (ok : IsOrdinal U.r k) (no : ¬ LongInjection (base U) a k) :
    ∃ l, isCardOf U.r a l ∧ U.r l k := by
  have F : modelsZF U.r := fun _ h => Z _ (.inr h)
  obtain ⟨l,⟨c,_⟩,_⟩ := cardinalExists _ F (Z _ (.inl rfl)) a
  refine ⟨l,c,?_⟩
  rcases (ordinalComparison _ F l k c.1 (ord ok)).1 with h|h|h
  · exact h
  · subst l
    exact (no (sizeInjections F c.2.1).2).elim
  · exact (no (injectionTrans F (inclusionInjection F (c.1.1 _ h)) (sizeInjections F c.2.1).2)).elim

open ExtenderTruth.Codes
theorem levels (F : modelsZF U.r) {k} (ok : IsOrdinal U.r k) :
    ∃ f, Local.Hierarchy (base U) k f ∧
      ∀ i X, graphValue U.r f i X → Core.transSet U.r X ∧ (∀ z, U.r z X ↔ inV U z i) := by
  obtain ⟨r,t,h⟩ := cumulativeHierarchy.{u}
  have H := h U.r F Fin.elim0
  obtain ⟨f,⟨gf,hf⟩,_⟩ := exactGraph U.r F t Fin.elim0 k
    (fun i hi => H.2.2.1 i (ordMember (ord ok) hi))
  refine ⟨f,⟨gf,?_⟩,?_⟩
  · intro i X hx z
    obtain ⟨hi,tx⟩ := (hf _ _).mp hx
    refine (levelForm F H tx z).trans ?_
    exact exists_congr fun j => exists_congr fun Y => and_congr_right fun hj =>
      and_congr ((hf _ _).trans (and_iff_right ((ord ok).1 i hi _ hj))).symm Iff.rfl
  · intro i X hx
    have tx := ((hf _ _).mp hx).2
    exact ⟨(H.2.2.2.1 _ _ tx).1,fun z => (inVIff F H tx z).symm⟩

/- Use definable induction on the set graph of the hierarchy. At each row,
regularity bounds the earlier enumerations and the strong limit condition
excludes a long injection. Choice then gives the next enumeration. -/
theorem smallLevelsInternal (Z : SetTheory.models U.r Core.ZFC) {k f}
    (ia : Inaccessible (base U) k) (C : Coding U.r k) (cg : C.coded)
    (H : Local.Hierarchy (base U) k f) (i X) (hx : graphValue U.r f i X) :
    ∃ l, isCardOf U.r X l ∧ U.r l k := by
  have F : modelsZF U.r := fun _ h => Z _ (.inr h)
  have o := opsOf (S := base U) (fun _ _ h => setExt F h) (localOfZFC Z k)
  have pack := packing o C cg
  let P := fun j => ∀ x, graphValue U.r f j x → ∃ d g, U.r d k ∧ ListsSet (base U) x d g
  have dp : D U.r (fun s : Unit → N => P (s ())) := by
    unfold P
    repeat' first | apply listsSetD (base U) | apply graphC | apply memC | apply D.and | apply D.ex | apply D.all | apply D.imp
  have step (j) (ih : ∀ l, U.r l j → P l) (x) (h : graphValue U.r f j x) :=
    smallCard Z ia.1 (noInjection o ia (levelIndex o pack ia H j
      ((H.1.1.1 j).mpr ⟨_,h⟩) x h ih))
  have all : ∀ j, P j := by
    apply setInduction F dp
    intro j ih x h
    obtain ⟨l,c,lt⟩ := step j ih x h
    obtain ⟨g,hg,rg,inj⟩ := c.2.1
    obtain ⟨w,hw,ew⟩ := Hartogs.inverse F rg inj
    refine ⟨l,w,lt,hw,fun z => (hg.1.1 z).trans ?_⟩
    exact exists_congr fun t => (ew t z).symm
  exact step i (fun j _ => all j) X hx


/-- A common indexing set, its target traces and the transfer of definable relations. -/
structure Bridge (U : World N) (V : World Q) (p : N → M) (q : Q → M) (a : N) (b : Q) : Prop where
  eq : p a = q b
  trace : ∀ y, ∃ x, ∀ i j, U.r i a → p i = q j → (U.r i x ↔ V.r j y)
  lift : ∀ R, Def₂ U.r R → ∃ g, ∀ i k j l, U.r i a → U.r k a → p i = q j → p k = q l →
    (graphValue V.r g j l ↔ R i k)

section
variable {S T Y : Iteration.Stage.{u}} {A : Active S Y T}
  {s : S.X → M} {t : T.X → M} {y : Y.X → M}

/- Keep the actual identity seeds throughout. Supplier subsets bounded in
the support have columns by niceness. Conversely each target name gives
a column whose trace is a set in the supplier. -/
theorem seedData (real : RealStep (V := base W) A s y t)
    (ZT : modelsZF T.r)
    (Z : SetTheory.models S.r Core.ZFC) (nice : A.Nice) :
    ∃ (d : A.B.Lg → T.X) (f : Fin 2 → T.X), (∀ i, t (d i) = s i.val) ∧
      (∀ w, ∃ x, ∀ i : A.B.Lg, S.r i.val x ↔ T.r (d i) w) ∧
      (∀ x a, S.r a A.B.support → setIncl S.r x a → ∃ w, ∀ i : A.B.Lg,
        T.r (d i) w ↔ S.r i.val x) ∧
      ∀ (v : Fin 2 → A.B.Lg) m z,
        graphValue T.r (f m) (d (A.B.large.pair (v 0) (v 1))) z ↔ z = d (v m) := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨I,H⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j hc hj
  choose g hg using proj A.fragment
  let d := fun b => A.repr (name A.F A.rank (I,b))
  have m (a b : A.B.Lg) (w : Fn A.B) (X : A.B.Input)
      (h : ∀ i j, A.B.s (ground i) (value w j) ↔ A.B.small.pair i j ∈ X.val) :
      T.r (d a) (A.repr (name A.F A.rank (w,b))) ↔ A.B.large.pair a b ∈ A.F.image X :=
    (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (I,a),name A.F A.rank (w,b)]).symm.trans
      ((member A.fragment A.F A.rank (I,a) (w,b)).trans
        (FiniteClosure.seedTest A.F I w H.identity X h a b))
  refine ⟨d,fun u => A.repr (j (g u).val),real.seeds I H.identity,?_,?_,?_⟩
  · intro w
    obtain ⟨⟨_,⟨v,b⟩,rfl⟩,rfl⟩ := A.repr.surjective w
    obtain ⟨_,X,hx,_⟩ := mapsAll A.fragment A.F (Core.mem (0 : Fin 2) 1) ![I,v]
    obtain ⟨x,_,ex⟩ := FiniteClosure.extractColumn A (localOfZFC Z _) X b
    refine ⟨x,fun i => (ex i).trans (m i b v X ?_).symm⟩
    intro a l
    rw [← H.identity]
    exact hx ![a,l]
  · intro x a ha sub
    by_cases ne : ∃ i, S.r i x
    · have pre : Present A.E.toShort x := by
        by_contra no
        exact nice.2.2 a ha ⟨x,by change setIncl A.B.r x a; rw [A.supply]; exact sub,no⟩
      obtain ⟨i,hi⟩ := ne
      have ix : A.B.r i x := A.supply.symm ▸ hi
      have il : A.B.r i A.B.support := by
        rw [A.supply]; exact SeedOrdinal.transitive nice.1.1 _ ha _ (sub i hi)
      obtain ⟨X,b,e⟩ := FiniteClosure.supplierColumn A x pre ⟨⟨i,il⟩,ix⟩
      obtain ⟨v,hv⟩ := FiniteClosure.columns A.fragment X
      exact ⟨_,fun l => (m l b v X hv).trans ((e l).symm.trans
        (iff_of_eq (congrArg (fun r => r l.val x) A.supply)))⟩
    · obtain ⟨w,hw⟩ := (emptySetSemantics T.r).mp
        (ZT _ (by simp [Core.ZF]))
      exact ⟨w,fun i => iff_of_false (hw _) (fun h => ne ⟨_,h⟩)⟩
  · intro v u z
    let b := A.B.large.pair (v 0) (v 1)
    have eq : name A.F A.rank (g u,b) = name A.F A.rank (I,v u) := by
      rw [same A.fragment,eqIff A.fragment]
      have h : codeGraph A.B.large.pair 1 ![v 0,v 1,b] := rfl
      apply ((SeedOrdinal.transferTest A.F (A.F.laws.coding 1) _).mpr h).mono
      intro w hw
      change A.B.small.pair (w (v 0)) (w (v 1)) = w b at hw
      change value (g u) (w b) = value I (w (v u))
      rw [← hw,H.identity]
      exact hg u (w ∘ v)
    obtain ⟨w,rfl⟩ := A.repr.surjective z
    let : Nonempty (Ult A.F A.rank) := ⟨w⟩
    have r := A.iso (Core.eval (0 : Fin 3) 1 2) ![j (g u).val,name A.F A.rank (I,b),w]
    simp only [Core.truth,evalReal] at r
    refine r.symm.trans ((H.evaluation (g u) b w).trans ?_)
    rw [eq]
    exact A.repr.injective.eq_iff.symm

/- Encode both indices below the paired bound. Restricting to that bound
ensures that every possible decoder input is an identity seed. -/
theorem indexBridge (real : RealStep (V := base W) A s y t)
    (U : World S.X) (V : World T.X) (ur : U.r = S.r) (vr : V.r = T.r)
    (Z : SetTheory.models U.r Core.ZFC) (G : modelsZF V.r) (nice : A.Nice)
    (a) (ha : U.r a A.B.support) : ∃ b, Bridge U V s t a b := by
  have zs : SetTheory.models S.r Core.ZFC := ur ▸ Z
  have gt : modelsZF T.r := vr ▸ G
  obtain ⟨d,f,e,out,inn,dec⟩ := seedData real gt zs nice
  have sr := A.supply
  rw [ur] at ha
  let k : A.B.Lg := ⟨a,sr.symm ▸ ha⟩
  have low {i} (h : S.r i a) : A.B.r i A.B.support := by
    rw [sr]; exact SeedOrdinal.transitive nice.1.1 _ ha _ h
  have matchIndex (i : A.B.Lg) {j} (eq : s i.val = t j) : d i = j :=
    real.target.inj ((e i).trans eq)
  refine ⟨d k,(e k).symm,?_,?_⟩
  · intro w
    obtain ⟨x,hx⟩ := out w
    refine ⟨x,?_⟩
    rw [ur,vr]
    intro i j hi eq
    rw [← matchIndex ⟨i,low hi⟩ eq]
    exact hx ⟨i,low hi⟩
  · rw [ur,vr]
    intro R dr
    let b := A.B.large.pair k k
    obtain ⟨x,sub,col⟩ := codedRelation A (localOfZFC zs _) k R (by rw [sr]; exact dr)
    obtain ⟨w,hw⟩ := inn x b.val (sr ▸ b.property) sub
    let L := fun i j => ∃ z, T.r z (d b) ∧ T.r z w ∧ graphValue T.r (f 0) z i ∧ graphValue T.r (f 1) z j
    have dl : Def₂ T.r L := by
      intro α i j
      unfold L
      repeat' first | apply memC | apply graphC | apply D.ex | apply D.and
    obtain ⟨g,hg⟩ := D01_09c1.relationSet gt (d k) dl
    refine ⟨g,?_⟩
    have dm (i j : A.B.Lg) : T.r (d i) (d j) ↔ S.r i.val j.val := by
      rw [← vm real.target,e,e,vm real.supplier]
    intro i j l m hi hj el em
    let u : A.B.Lg := ⟨i,low hi⟩
    let v : A.B.Lg := ⟨j,low hj⟩
    rw [← matchIndex u el,← matchIndex v em,hg _ _ ((dm u k).mpr hi) ((dm v k).mpr hj)]
    constructor
    · rintro ⟨z,hz,hw',h₀,h₁⟩
      have h := (vm real.target).mpr hz
      rw [e] at h
      obtain ⟨c,hc,ec⟩ := (real.supplier.members _ _).mp h
      let r : A.B.Lg := ⟨c,by rw [sr]; exact SeedOrdinal.transitive nice.1.1 _ (sr ▸ b.property) _ hc⟩
      obtain ⟨u',v',ep⟩ := A.B.large.onto r
      have ez : d (A.B.large.pair u' v') = z := ep.symm ▸ matchIndex r ec
      subst z
      have inj : Function.Injective d := fun i j eq => Subtype.ext (real.supplier.inj
        ((e i).symm.trans ((congrArg t eq).trans (e j))))
      have eu : u = u' := inj ((dec ![u',v'] 0 _).mp h₀)
      have ev : v = v' := inj ((dec ![u',v'] 1 _).mp h₁)
      subst u' v'
      exact ((col _ _).mp ((hw _).mp hw')).2.2
    · intro h
      have h' := (col u v).mpr ⟨hi,hj,h⟩
      exact ⟨_,(dm _ b).mpr (sub _ h'),(hw _).mpr h',
        (dec ![u,v] 0 _).mpr rfl,(dec ![u,v] 1 _).mpr rfl⟩
end

theorem viewWorld {S : Iteration.Stage.{u}} {s : S.X → M} (v : View (base W) S s)
    {U : World S.X} (e : U.r = S.r) : View (base W) (base U) s :=
  ⟨v.inj,fun x z => by change _ ↔ ∃ y, U.r y x ∧ s y = z; rw [e]; exact v.members _ _⟩

section
variable (F : modelsZF W.r) (G : modelsZF U.r) (J : modelsZF V.r)
    (vp : View (base W) (base U) p) (vq : View (base W) (base V) q)
    {a : N} {b : Q} (B : Bridge U V p q a b) {X : N}

/- Enumerate a transitive set and lift its membership relation. Every
nonempty target subset of indices has a supplier trace, so internal
Foundation proves minimality. Compare the resulting collapse by ambient
set induction on a predicate using the two set graphs. -/
include vp vq B G J F in
theorem copyIndex (tr : Core.transSet U.r X) (c : isCardOf U.r X a) :
    ∃ f g, graphOn U.r f X ∧ graphOn V.r g b ∧
      (∀ i, U.r i a ↔ ∃ x, graphValue U.r f x i) ∧
      ∀ x i j y, graphValue U.r f x i → p i = q j → graphValue V.r g j y → p x = q y := by
  have dia := diagram vp vq
  obtain ⟨f,gf,rf,inj⟩ := c.2.1
  let R := fun i k => ∃ x y, graphValue U.r f x i ∧ graphValue U.r f y k ∧ U.r x y
  obtain ⟨r,hr⟩ := B.lift R (by
    intro α i j
    unfold R
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and)
  have dom {x i} (h : graphValue U.r f x i) := (gf.1.1 x).mpr ⟨i,h⟩
  have ran {x i} (h : graphValue U.r f x i) := (rf i).mpr ⟨x,h⟩
  have read {j} (hj : V.r j b) : ∃ x i, graphValue U.r f x i ∧ p i = q j := by
    obtain ⟨i,hi⟩ := dia.right B.eq j hj
    obtain ⟨x,hx⟩ := (rf i).mp ((dia.mem hi B.eq).mpr hj)
    exact ⟨x,i,hx,hi⟩
  have edge {x i j y k l} (hx : graphValue U.r f x i) (e : p i = q j)
      (hy : graphValue U.r f y k) (e' : p k = q l) :
      graphValue V.r r j l ↔ U.r x y := by
    refine (hr i k j l (ran hx) (ran hy) e e').trans ?_
    constructor
    · rintro ⟨u,v,hu,hv,h⟩
      rwa [inj _ _ _ hu hx,inj _ _ _ hv hy] at h
    exact fun h => ⟨_,_,hx,hy,h⟩
  have wf : Core.Recursion.minimalProperty V.r b r := by
    rintro z sub ⟨j,hj⟩
    obtain ⟨w,hw⟩ := B.trace z
    let P := fun x => ∃ i, graphValue U.r f x i ∧ U.r i w
    obtain ⟨d,hd⟩ := Factor.Tree.subset G X P (by
      unfold P
      repeat' first | apply graphC | apply memC | apply D.ex | apply D.and)
    obtain ⟨x,i,hx,e⟩ := read (sub _ hj)
    obtain ⟨y,hy,mn⟩ := minimalMember G d ⟨x,(hd _).mpr
      ⟨dom hx,_,hx,(hw _ _ (ran hx) e).mpr hj⟩⟩
    obtain ⟨_,k,hk,kw⟩ := (hd _).mp hy
    obtain ⟨l,el⟩ := dia.left B.eq k (ran hk)
    refine ⟨l,(hw _ _ (ran hk) el).mp kw,fun u hu h => ?_⟩
    obtain ⟨v,t,hv,et⟩ := read (sub _ hu)
    exact mn v ((hd _).mpr ⟨dom hv,_,hv,(hw _ _ (ran hv) et).mpr hu⟩)
      ((edge hv et hk el).mp h)
  have ext : Collapse.extensional (fun x => V.r x b) (graphValue V.r r) := by
    intro j hj l hl eq
    obtain ⟨x,i,hx,e⟩ := read hj
    obtain ⟨y,k,hy,u⟩ := read hl
    have xy : x = y := by
      apply setExt G
      intro z
      by_cases h : U.r z X
      · obtain ⟨m,hm⟩ := (gf.1.1 z).mp h
        obtain ⟨n,en⟩ := dia.left B.eq m (ran hm)
        exact (edge hm en hx e).symm.trans ((eq n ((dia.mem en B.eq).mp (ran hm))).trans
          (edge hm en hy u))
      exact iff_of_false (fun l => h (tr _ (dom hx) _ l)) (fun l => h (tr _ (dom hy) _ l))
    subst y
    exact (dia.eq e u).mp ((gf.1.2 _ (dom hx)).unique hx hy)
  obtain ⟨Y,g,iso,eqn,_⟩ := Mostowski.sets _ J b r wf ext
  let P := fun z => ∀ i y, graphValue W.r (p f) z i → graphValue W.r (q g) i y → z = y
  have all : ∀ z, P z := by
    refine setInduction F (P := P) ?_ ?_
    · unfold P
      repeat' first | apply graphC | apply deq | apply D.all | apply D.imp
    intro z ih i w hz hw
    obtain ⟨x,t,ex,et,hx⟩ := (diagram vp vid).rev.val (f := p f) (g := f) rfl hz
    obtain ⟨j,y,ej,ey,hy⟩ := (diagram vq vid).rev.val (f := q g) (g := g) rfl hw
    change p x = z at ex
    change p t = i at et
    change q j = i at ej
    change q y = w at ey
    subst z i w
    have prev {v m n u} (hv : graphValue U.r f v m) (en : p m = q n)
        (hu : graphValue V.r g n u) (lt : U.r v x) : p v = q u :=
      ih _ ((vm vp).mpr lt) _ _ ((vg vp).mpr hv) (en.symm ▸ (vg vq).mpr hu)
    apply setExt F
    intro l
    refine (vp.members _ _).trans (Iff.trans ?_ (vq.members _ _).symm)
    constructor
    · rintro ⟨v,lt,rfl⟩
      obtain ⟨m,hm⟩ := (gf.1.1 _).mp (tr _ (dom hx) _ lt)
      obtain ⟨n,en⟩ := dia.left B.eq m (ran hm)
      have nb := (dia.mem en B.eq).mp (ran hm)
      obtain ⟨u,hu⟩ := (iso.1.1.1 n).mp nb
      exact ⟨u,(eqn _ _ hy _).mpr ⟨n,nb,(edge hm en hx ej.symm).mpr lt,hu⟩,
        (prev hm en hu lt).symm⟩
    · rintro ⟨u,lt,rfl⟩
      obtain ⟨n,nb,h,hu⟩ := (eqn _ _ hy _).mp lt
      obtain ⟨v,m,hm,en⟩ := read nb
      have vx := (edge hm en hx ej.symm).mp h
      exact ⟨v,vx,prev hm en hu vx⟩
  refine ⟨f,g,gf,iso.1,rf,fun x i j y hx e hy => ?_⟩
  exact all _ _ _ ((vg vp).mpr hx) (e.symm ▸ (vg vq).mpr hy)

def Complete (W : World M) (U : World N) (p : N → M) (q : Q → M) (X : N) :=
  (∀ x, U.r x X → ∃ y, p x = q y) ∧
  ∀ y, setIncl W.r (q y) (p X) → ∃ x, p x = q y

/- Pull a target subset back along the collapse graph, take its ordinal
trace and separate in the original transitive set. -/
include vp vq B G J F in
theorem completeIndex (tr : Core.transSet U.r X) (c : isCardOf U.r X a) :
    Complete W U p q X := by
  obtain ⟨f,g,gf,gg,rf,eq⟩ := copyIndex F G J vp vq B tr c
  have dia := diagram vp vq
  have read (x) (hx : U.r x X) :
      ∃ i j y, graphValue U.r f x i ∧ U.r i a ∧ p i = q j ∧ V.r j b ∧
        graphValue V.r g j y ∧ p x = q y := by
    obtain ⟨i,hi⟩ := (gf.1.1 _).mp hx
    have ia := (rf _).mpr ⟨x,hi⟩
    obtain ⟨j,e⟩ := dia.left B.eq _ ia
    have jb := (dia.mem e B.eq).mp ia
    obtain ⟨y,hy⟩ := (gg.1.1 _).mp jb
    exact ⟨i,j,y,hi,ia,e,jb,hy,eq _ _ _ _ hi e hy⟩
  constructor
  · intro x hx
    obtain ⟨_,_,y,_,_,_,_,_,e⟩ := read _ hx
    exact ⟨_,e⟩
  intro y sub
  let P := fun j => ∃ z, graphValue V.r g j z ∧ V.r z y
  obtain ⟨w,hw⟩ := Factor.Tree.subset J b P (by
    unfold P
    repeat' first | apply graphC | apply memC | apply D.ex | apply D.and)
  obtain ⟨u,hu⟩ := B.trace w
  let R := fun x => ∃ i, graphValue U.r f x i ∧ U.r i u
  obtain ⟨r,hr⟩ := Factor.Tree.subset G X R (by
    unfold R
    repeat' first | apply graphC | apply memC | apply D.ex | apply D.and)
  have iff (x) (hx : U.r x X) : U.r x r ↔ W.r (p x) (q y) := by
    obtain ⟨i,j,z,hi,ia,e,jb,hz,ex⟩ := read _ hx
    rw [hr,and_iff_right hx,ex]
    change _ ↔ (base W).r _ _
    rw [vm vq]
    constructor
    · rintro ⟨i',hi',h⟩
      obtain rfl := (gf.1.2 x hx).unique hi hi'
      obtain ⟨_,z',hz',h'⟩ := (hw _).mp ((hu i j ia e).mp h)
      rwa [(gg.1.2 j jb).unique hz hz']
    exact fun h => ⟨_,hi,(hu _ _ ia e).mpr ((hw _).mpr ⟨jb,_,hz,h⟩)⟩
  refine ⟨r,setExt F fun l => (vp.members _ _).trans ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (iff x ((hr _).mp hx).1).mp hx
  intro h
  obtain ⟨x,hx,rfl⟩ := (vp.members _ _).mp (sub _ h)
  exact ⟨x,(iff _ hx).mpr h,rfl⟩

include vp in
theorem subView {x z} : setIncl U.r x z ↔ setIncl W.r (p x) (p z) := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := (vp.members _ _).mp hi
    exact (vm vp).mpr (h j hj)
  exact fun h j hj => (vm vp).mp (h _ ((vm vp).mpr hj))

/- Compare hierarchy rows by ambient induction. Each member of a row is
a subset of an earlier row, so completeness handles the reverse inclusion. -/
include F vp vq in
theorem agreeLevels {c d f g} (hf : Local.Hierarchy (base U) c f)
    (oc : IsOrdinal U.r c) (od : IsOrdinal V.r d)
    (hg : Local.Hierarchy (base V) d g) (full : Complete W U p q X)
    (inX : ∀ i A, graphValue U.r f i A → setIncl U.r A X ∧ ∀ z, setIncl U.r z A → U.r z X)
    {i j A B} (e : p i = q j) (ha : graphValue U.r f i A) (hb : graphValue V.r g j B) :
    p A = q B := by
  let P := fun l => ∀ x y, graphValue W.r (p f) l x → graphValue W.r (q g) l y → x = y
  have all : ∀ l, P l := by
    refine setInduction F (P := P) ?_ ?_
    · unfold P
      repeat' first | apply graphC | apply deq | apply D.all | apply D.imp
    intro l ih x y hx hy
    obtain ⟨u,a,eu,ea,ua⟩ := (diagram vp vid).rev.val (f := p f) (g := f) rfl hx
    obtain ⟨v,b,ev,eb,vb⟩ := (diagram vq vid).rev.val (f := q g) (g := g) rfl hy
    change p u = l at eu
    change q v = l at ev
    change p a = x at ea
    change q b = y at eb
    subst x y l
    have dia := diagram vp vq
    have prev {m n r s} (lt : U.r m u) (h : p m = q n)
        (mr : graphValue U.r f m r) (ns : graphValue V.r g n s) : p r = q s :=
      ih _ ((vm vp).mpr lt) _ _ ((vg vp).mpr mr) (h.symm ▸ (vg vq).mpr ns)
    refine setExt F fun z => (vp.members _ _).trans (Iff.trans ?_ (vq.members _ _).symm)
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨m,r,lt,mr,sub⟩ := (hf.2 _ _ ua _).mp hw
      obtain ⟨n,h⟩ := dia.left ev.symm _ lt
      have nv := (dia.mem h ev.symm).mp lt
      obtain ⟨s,ns⟩ := (hg.1.1.1 n).mp (SeedOrdinal.transitive
        od _ ((hg.1.1.1 _).mpr ⟨_,vb⟩) _ nv)
      obtain ⟨w',ew⟩ := full.1 w ((inX _ _ mr).2 _ sub)
      refine ⟨w',(hg.2 _ _ vb _).mpr ⟨n,s,nv,ns,(subView vq).mpr ?_⟩,ew.symm⟩
      rw [← ew,← prev lt h mr ns]
      exact (subView vp).mp sub
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨n,s,nv,ns,sub⟩ := (hg.2 _ _ vb _).mp hw
      obtain ⟨m,h⟩ := dia.right ev.symm _ nv
      have lt := (dia.mem h ev.symm).mpr nv
      obtain ⟨r,mr⟩ := (hf.1.1.1 m).mp (SeedOrdinal.transitive
        oc _ ((hf.1.1.1 _).mpr ⟨_,ua⟩) _ lt)
      have wr : setIncl W.r (q w) (p r) := by
        rw [prev lt h mr ns]; exact (subView vq).mp sub
      obtain ⟨w',ew⟩ := full.2 w (fun z hz => (subView vp).mp (inX _ _ mr).1 z (wr z hz))
      exact ⟨w',(hf.2 _ _ ua _).mpr ⟨m,r,lt,mr,(subView vp).mpr (ew.symm ▸ wr)⟩,ew⟩
  exact all _ _ _ ((vg vp).mpr ha) (e.symm ▸ (vg vq).mpr hb)
end

structure Stair (U : World N) (k : N) (L : ℕ → N) : Prop where
  start : ∀ x, U.r x (L 0) ↔ inV U x k
  tr : ∀ n, Core.transSet U.r (L n)
  pow : ∀ n x, U.r x (L (n+1)) ↔ setIncl U.r x (L n)

theorem stair (G : modelsZF U.r) {k} (ok : IsOrdinal U.r k) :
    ∃ L, Stair U k L := by
  obtain ⟨d,od,_,kd⟩ := D01_09c5.nextOrd G ok
  obtain ⟨f,hf,tf⟩ := levels G od
  obtain ⟨A,ha⟩ := (hf.1.1.1 k).mp kd
  choose P hp using power G
  let L : ℕ → N := Nat.rec A (fun _ x => P x)
  have pw (n : ℕ) (x) : U.r x (L (n+1)) ↔ setIncl U.r x (L n) := hp _ _
  refine ⟨L,(tf _ _ ha).2,?_,pw⟩
  intro n
  induction n with
  | zero => exact (tf _ _ ha).1
  | succ n ih =>
    exact fun x hx y hy => (pw n y).mpr (ih y ((pw n x).mp hx y hy))

theorem rankClosed (G : modelsZF U.r) {c X} (dc : Domain U c)
    (ex : ∀ z, U.r z X ↔ inV U z c) :
    (∀ i A, U.r i c → (∀ z, U.r z A ↔ inV U z i) →
      setIncl U.r A X ∧ ∀ z, setIncl U.r z A → U.r z X) ∧
    (∀ a b, U.r a X → (∀ z, U.r z b ↔ setIncl U.r z a) → U.r b X) := by
  obtain ⟨r,t,h⟩ := cumulativeHierarchy.{u}
  have H := h U.r G Fin.elim0
  obtain ⟨Y,hY⟩ := (H.2.2.1 c (ord dc.1)).exists
  obtain rfl : X = Y := setExt G fun z => (ex z).trans (inVIff G H hY z)
  constructor
  · intro i A hi ha
    refine ⟨fun z hz => (ex z).mpr (inVMono G dc.1 hi ((ha z).mp hz)),?_⟩
    obtain ⟨B,hB⟩ := (H.2.2.1 i (ordMember (ord dc.1) hi)).exists
    obtain rfl : A = B := setExt G fun z => (ha z).trans (inVIff G H hB z)
    exact fun z hz => (levelForm G H hY z).mpr ⟨i,A,hi,hB,hz⟩
  intro a b ha hb
  obtain ⟨i,A,hi,hA,sub⟩ := (levelForm G H hY a).mp ha
  obtain ⟨j,ij,jc⟩ := dc.2.2 _ hi
  obtain ⟨B,hB⟩ := (H.2.2.1 _ (ordMember (ord dc.1) jc)).exists
  exact (levelForm G H hY b).mpr ⟨j,B,jc,hB,fun z hz => (levelForm G H hB z).mpr
    ⟨i,A,ij,hA,fun x hx => sub _ ((hb _).mp hz _ hx)⟩⟩

theorem commonStairs (F : modelsZF W.r) (G : modelsZF U.r) (J : modelsZF V.r)
    (vp : View (base W) (base U) p) (vq : View (base W) (base V) q)
    {k l c X} (dc : Domain U c) (kc : U.r k c) (ol : IsOrdinal V.r l) (eq : p k = q l)
    (ex : ∀ z, U.r z X ↔ inV U z c) (full : Complete W U p q X) :
    ∃ L R, Stair U k L ∧ Stair V l R ∧ ∀ n, p (L n) = q (R n) := by
  have ok := D01_09c5.asOrd.mpr (ordMember (ord dc.1) kc)
  obtain ⟨L,tl⟩ := stair G ok
  obtain ⟨R,tr⟩ := stair J ol
  obtain ⟨d,od,_,ld⟩ := D01_09c5.nextOrd J ol
  obtain ⟨f,hf,tf⟩ := levels G dc.1
  obtain ⟨g,hg,tg⟩ := levels J od
  obtain ⟨ha,hb⟩ := rankClosed G dc ex
  have read {A} (h : graphValue U.r f k A) : A = L 0 :=
    setExt G fun z => ((tf _ _ h).2 z).trans (tl.start z).symm
  have fa : graphValue U.r f k (L 0) := by
    obtain ⟨A,h⟩ := (hf.1.1.1 _).mp kc
    exact read h ▸ h
  have gb : graphValue V.r g l (R 0) := by
    obtain ⟨B,h⟩ := (hg.1.1.1 _).mp ld
    have e : B = R 0 := setExt J fun z => ((tg _ _ h).2 z).trans (tr.start z).symm
    exact e ▸ h
  have low (n) : U.r (L n) X := by
    induction n with
    | zero => exact (ha k _ kc tl.start).2 _ fun _ => id
    | succ n ih => exact hb _ _ ih (tl.pow n)
  refine ⟨L,R,tl,tr,?_⟩
  intro n
  induction n with
  | zero =>
    exact agreeLevels F vp vq hf dc.1 od hg full
      (fun i A h => ha i A ((hf.1.1.1 _).mpr ⟨_,h⟩) (tf _ _ h).2) eq fa gb
  | succ n ih =>
    refine setExt F fun z => (vp.members _ _).trans (Iff.trans ?_ (vq.members _ _).symm)
    constructor
    · rintro ⟨a,h,rfl⟩
      have ax := (down G ((ex _).mp (low (n+1))) h)
      obtain ⟨b,e⟩ := full.1 a ((ex _).mpr ax)
      refine ⟨b,(tr.pow _ _).mpr ((subView vq).mpr ?_),e.symm⟩
      rw [← e,← ih]
      exact (subView vp).mp ((tl.pow _ _).mp h)
    · rintro ⟨b,h,rfl⟩
      have u := (subView vq).mp ((tr.pow _ _).mp h)
      rw [← ih] at u
      have s : setIncl U.r (L n) X :=
        fun a m => (ex _).mpr (down G ((ex _).mp (low n)) m)
      obtain ⟨a,e⟩ := full.2 b (fun x hx => (subView vp).mp s x (u x hx))
      exact ⟨a,(tl.pow _ _).mpr ((subView vp).mpr (e.symm ▸ u)),e⟩

theorem beforeView {S T : Iteration.Stage.{u}} {f : S.X → T.X} (v : View T S f)
    (x y a b : S.X) :
    PairBefore T.r (f x) (f y) (f a) (f b) ↔ PairBefore S.r x y a b := by
  have mx (i j k) : Maximum T.r (f i) (f j) (f k) ↔ Maximum S.r i j k := by
    simp only [Maximum,vm v,v.inj.eq_iff]
  have lift {i j z} (h : Maximum T.r (f i) (f j) z) : ∃ k, z = f k :=
    h.elim (fun t => ⟨_,t.1⟩) (fun t => ⟨_,t.1⟩)
  constructor
  · rintro ⟨s,t,h,k,r⟩
    obtain ⟨i,rfl⟩ := lift h
    obtain ⟨j,rfl⟩ := lift k
    exact ⟨i,j,(mx _ _ _).mp h,(mx _ _ _).mp k,by simpa only [vm v,v.inj.eq_iff] using r⟩
  · rintro ⟨s,t,h,k,r⟩
    exact ⟨_,_,(mx _ _ _).mpr h,(mx _ _ _).mpr k,by simpa only [vm v,v.inj.eq_iff] using r⟩

theorem rebase (vp : View (base W) (base U) p) (vq : View (base W) (base V) q)
    {k} (ok : IsOrdinal U.r k) (e : Over V) (h : p k = q e.B.κ) :
    ∃ B : PreExtender.Base Q N, B.s = U.r ∧ B.cut = k ∧ ChangeBase.supplier B = e.B ∧
      ∀ i : B.K, p (ground i) = q i.val := by
  have dia : Diagram U.r e.B.r (fun x y => p x = q y) := by
    rw [e.ambient]; exact diagram vp vq
  have get (i : e.B.K) : ∃ j : Below U.r k, p j.val = q i.val := by
    obtain ⟨x,hx⟩ := dia.right h _ i.property
    exact ⟨⟨x,(dia.mem hx h).mpr i.property⟩,hx⟩
  choose f hf using get
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      exact Subtype.ext ((dia.eq (hf i) (hf j)).mp (congrArg Subtype.val eq))
    · intro j
      obtain ⟨i,hi⟩ := dia.left h _ j.property
      let u : e.B.K := ⟨i,(dia.mem hi h).mp j.property⟩
      exact ⟨u,Subtype.ext ((dia.eq (hf u) hi).mpr rfl)⟩
  let E := Equiv.ofBijective f bij
  let P := fun x y => E (e.B.small.pair (E.symm x) (E.symm y))
  have ep (i j) : P (E i) (E j) = E (e.B.small.pair i j) := by simp [P]
  have so (i j) : U.r (E i).val (E j).val ↔ e.B.r i.val j.val := dia.mem (hf i) (hf j)
  have order (i j a b) : U.r (P i j).val (P a b).val ↔ PairBefore U.r i.val j.val a.val b.val := by
    obtain ⟨i,rfl⟩ := E.surjective i
    obtain ⟨j,rfl⟩ := E.surjective j
    obtain ⟨a,rfl⟩ := E.surjective a
    obtain ⟨b,rfl⟩ := E.surjective b
    have m (i) : p (E i).val = q i.val := hf i
    have hrel (x y z w : Q) : PairBefore e.B.r x y z w ↔ PairBefore V.r x y z w := by rw [e.ambient]
    rw [ep,ep,so,e.B.small.order,hrel]
    exact (beforeView vq _ _ _ _).symm.trans (by rw [← m,← m,← m,← m]; exact beforeView vp _ _ _ _)
  let C : Coding U.r k := {
    ord := ok
    pair := P
    onto := by
      intro z
      obtain ⟨i,j,hij⟩ := e.B.small.onto (E.symm z)
      exact ⟨E i,E j,by rw [ep,hij,E.apply_symm_apply]⟩
    inj := by
      intro i j a b h'
      obtain ⟨l,r⟩ := e.B.small.inj _ _ _ _ (E.injective h')
      exact ⟨E.symm.injective l,E.symm.injective r⟩
    order := order }
  let B : PreExtender.Base Q N := ⟨e.B.r,U.r,e.B.κ,e.B.support,k,e.B.lt,e.B.small,
    e.B.large,e.B.ambientCode,C,e.B.incl,E,so,fun i j => (ep i j).symm,e.B.restrictPair⟩
  exact ⟨B,rfl,rfl,normalize e,hf⟩

section
variable {B : PreExtender.Base Q N} {L : ℕ → N} {R : ℕ → Q}

theorem stairTower (G : modelsZF U.r) (h : B.s = U.r) (t : Stair U B.cut L) :
    Tower B L := by
  have o := B.ground.ord
  rw [h] at o
  constructor
  · unfold DomainCopy.Sub
    rw [h]
    exact fun i hi => (t.start i).mpr (ordinalInV G o hi)
  · intro n
    unfold DomainCopy.Sub
    rw [h]
    exact fun x hx => (t.pow _ _).mpr (t.tr n x hx)
  · unfold DomainCopy.Sub
    rw [h]
    exact fun n x => (t.pow _ _).mpr

variable {D : N → Q → Prop} (dia : Diagram B.s B.r D)
    (cut : D B.cut B.κ) (coord : ∀ i : B.K, D (ground i) i.val)
    (tl : Tower B L) (tr : Tower (ChangeBase.supplier B) R) (eq : ∀ n, D (L n) (R n))

include dia cut coord tl tr eq in
theorem agree : ChangeBase.Agree B := by
  intro A
  constructor
  · rintro ⟨x,sub,hx⟩
    obtain ⟨y,h⟩ := dia.left (eq 1) x (tl.power 0 x fun j hj => tl.start _ (sub j hj))
    refine ⟨y,?_,fun i => (hx i).trans (dia.mem (coord i) h)⟩
    intro i hi
    obtain ⟨j,hj⟩ := dia.right h i hi
    exact (dia.mem hj cut).mp (sub j ((dia.mem hj h).mpr hi))
  · rintro ⟨y,sub,hy⟩
    obtain ⟨x,h⟩ := dia.right (eq 1) y (tr.power 0 y fun j hj => tr.start _ (sub j hj))
    refine ⟨x,?_,fun i => (hy i).trans (dia.mem (coord i) h).symm⟩
    intro j hj
    obtain ⟨i,hi⟩ := dia.left h j hj
    exact (dia.mem hi cut).mpr (sub i ((dia.mem hi h).mp hj))

/- The two decoding functions have graphs in the third successor rank.
Moving those graphs gives set parameters for decoding in the parent. -/
include dia cut coord tr eq in
theorem movedProjection (Z : SetTheory.models B.r Core.ZFC) (m : Fin 2) :
    ∃ f : Fn B, ∀ t : Fin 2 → B.K, value f (B.small.pair (t 0) (t 1)) = ground (t m) := by
  let C := ChangeBase.supplier B
  have cm : DomainCopy.Common (B := C) (C := B) (Equiv.refl _) (flip D) (R 0) :=
    fromGraphs (B := C) (C := B) (R := flip D) dia.rev (Equiv.refl _) cut coord (fun f hf => dia.right (eq 3) _ (tr.bound 0 f hf))
  obtain ⟨g,hg⟩ := proj (ChangeBase.supplyingFragment (B := B) Z) m
  have small : Within g (R 0) := by
    intro i
    obtain ⟨j,k,rfl⟩ := C.small.onto i
    have h : value g (C.small.pair j k) = ground (![j,k] m) := hg ![j,k]
    rw [h]
    exact tr.start _ (C.identify (![j,k] m)).property
  obtain ⟨f,hf⟩ := cm g small
  refine ⟨f,fun t => ?_⟩
  have h : D (value f (B.small.pair (t 0) (t 1))) (value g (C.small.pair (t 0) (t 1))) :=
    hf (B.small.pair (t 0) (t 1))
  have h' : value g (C.small.pair (t 0) (t 1)) = (t m).val := hg t
  rw [h'] at h
  exact (dia.eq h (coord _)).mpr rfl

include dia cut coord tr eq in
theorem changedFragment (Z : SetTheory.models B.r Core.ZFC) (T : SetTheory.models B.s Core.ZFC) :
    Fragment B := by
  obtain ⟨f,hf⟩ := movedProjection dia cut coord tr eq Z 0
  obtain ⟨g,hg⟩ := movedProjection dia cut coord tr eq Z 1
  have pres : Presents B.ground projections := by
    refine ⟨f.val,g.val,?_⟩
    intro x y z
    obtain ⟨i,rfl⟩ := B.identify.surjective x
    obtain ⟨j,rfl⟩ := B.identify.surjective y
    obtain ⟨k,rfl⟩ := B.identify.surjective z
    obtain ⟨a,b,rfl⟩ := B.small.onto k
    let _ := Core.interpret B.s
    unfold entry projections Core.truth
    rw [FirstOrder.Language.Formula.realize_inf,evalReal,evalReal,← B.samePair,
      B.identify.injective.eq_iff]
    have read (h : Fn B) (c d : B.K) (v : value h (B.small.pair a b) = ground c) :
        graphValue B.s h.val (ground (B.small.pair a b)) (ground d) ↔ d = c := by
      have e := readVal h (B.small.pair a b)
      rw [v] at e
      exact ⟨fun u => B.identify.injective (Subtype.ext
        ((h.property.1.2 _ (B.identify _).property).unique u e)),fun u => u.symm ▸ e⟩
    refine (and_congr (read f a i (hf ![a,b])) (read g b j (hg ![a,b]))).trans ?_
    exact ⟨fun ⟨u,v⟩ => congrArg₂ B.small.pair u v,B.small.inj _ _ _ _⟩
  have sep : Sep B.s B.cut := fun n p v => (separationSemantics _ p).mp
    (T _ (.inr (.inl (.inr ⟨_,_,rfl⟩)))) _ v
  apply fragmentOfInstances (CopyCut.SegmentTruth.decoder sep pres)
  · intro n p v a _
    exact (localOfZFC (S := ⟨N,inferInstance,B.s⟩) T a).2 n p v
  exact fun n p => T _ (.inr (.inl (.inr ⟨_,_,rfl⟩)))

include dia cut coord tl tr eq in
theorem transferData (Z : SetTheory.models B.r Core.ZFC) (T : SetTheory.models B.s Core.ZFC)
    {C : PreExtender.Base Q Q} (e : ChangeBase.supplier B = C) (E : Extender C) :
    ChangeBase.Agree B ∧ Fragment B ∧ ∃ (G : Extender (ChangeBase.supplier B)) (F : Short B),
    HEq G E ∧ ChangeBase.Uses G.toShort F ∧ ∃ H : Shared F E.toShort D, ∀ j, (H.l j).val = j.val := by
  subst C
  have a := agree dia cut coord tl tr eq
  obtain ⟨F,u,_⟩ := ChangeBase.transfer a E.toShort
  refine ⟨a,changedFragment dia cut coord tr eq Z T,E,F,HEq.rfl,u,
    ⟨Equiv.refl _,Equiv.refl _,dia,cut,coord,?_⟩,fun _ => rfl⟩
  intro X Y h i j
  have same : X.val = Y.val := by
    ext z
    obtain ⟨l,m,rfl⟩ := B.small.onto z
    exact h l m
  rw [u X Y same]
  rfl
end

theorem activeCover {S T Y : Iteration.Stage.{u}} {A : Active S Y T}
    {s : S.X → M} {t : T.X → M} {y : Y.X → M}
    (real : RealStep (V := base W) A s y t)
    (U : World S.X) (V : World T.X) (ur : U.r = S.r) (vr : V.r = T.r)
    (F : modelsZF W.r) (Z : SetTheory.models U.r Core.ZFC) (G : modelsZF V.r)
    (nice : A.Nice) {c} (lt : U.r c A.B.support) :
    ∃ X, (∀ z, U.r z X ↔ inV U z c) ∧ Complete W U s t X := by
  have vp := viewWorld real.supplier ur
  have vq := viewWorld real.target vr
  have ia : Inaccessible (base U) A.B.support := by
    unfold Inaccessible
    simp only [base,ur]
    exact nice.1
  have code : ∃ C : Coding U.r A.B.support, C.coded := by
    rw [ur,← A.supply]
    exact ⟨_,A.B.ambientCode⟩
  obtain ⟨C,cg⟩ := code
  obtain ⟨f,hf,tf⟩ := levels (U := U) (fun _ h => Z _ (.inr h)) ia.1
  obtain ⟨X,hx⟩ := (hf.1.1.1 _).mp lt
  obtain ⟨l,card,hl⟩ := smallLevelsInternal Z ia C cg hf c X hx
  obtain ⟨b,br⟩ := indexBridge real U V ur vr Z G nice l hl
  exact ⟨X,(tf _ _ hx).2,completeIndex F (fun _ h => Z _ (.inr h)) G vp vq br
    (tf _ _ hx).1 card⟩

/- Prepare the application to the even parent in FND06-D01-09e3.
Only the duplicate identities or the last support gap are needed here.
The new extender’s strength and global bounds enter the later application. -/
theorem prepare : prepareExpected.{u} := by
  intro M _ W P A h n D i a E O U V ur vr κ e ia eq gap _ _ _ _ _ _
  have vp := viewWorld (D.view i (Nat.le_succ i)) ur
  have vq := viewWorld (D.view a le_rfl) vr
  have Z : SetTheory.models U.r Core.ZFC :=
    models (U := U) (zfc h) (j := D.j i) (by rw [ur]; exact D.elem _ (Nat.le_succ i))
  have T : SetTheory.models V.r Core.ZFC :=
    models (U := V) (zfc h) (j := D.j a) (by rw [vr]; exact D.elem _ le_rfl)
  have G : modelsZF U.r := fun _ r => Z _ (.inr r)
  have J : modelsZF V.r := fun _ r => T _ (.inr r)
  have ok : IsOrdinal U.r κ := D01_09c5.asOrd.mpr (TypeArchive.cardinalOfInacc ia).1.1
  have ol : IsOrdinal V.r e.B.κ := e.ambient ▸ e.B.small.ord
  have cover : ∃ c X, Domain U c ∧ U.r κ c ∧
      (∀ z, U.r z X ↔ inV U z c) ∧ Complete W U (D.p i) (D.p a) X := by
    by_cases zero : n = 0
    · obtain ⟨c,dc,kc⟩ := Uniform.largerDomain G ok
      obtain ⟨X,hX⟩ := closedLevel G dc
      refine ⟨c,X,dc,kc,fun z => (hX.level z).symm,?_,?_⟩
      · intro x _
        refine ⟨D.j a (D.p i x),?_⟩
        have dup : ∀ z, D.p a (D.j a z) = z := by
          have ha : a = 1 := by simp [a,i,zero]
          rw [ha]
          exact D.duplicate
        exact (dup _).symm
      · intro y _
        refine ⟨D.j i (D.p a y),?_⟩
        have root : ∀ z, D.p i (D.j i z) = z := by
          have hi : i = 0 := by simp [i,zero]
          rw [hi]
          exact D.root
        exact root _
    · obtain ⟨b,hb⟩ := D.active i (by unfold i; omega) (Nat.lt_succ_self i)
      obtain ⟨c,dc,kc,lt⟩ := gap b hb
      obtain ⟨X,hX⟩ := activeCover (D.steps _ _ hb).1 U V ur vr (zf h) Z J (D.nice.1 _ _ hb) lt
      exact ⟨c,X,dc,kc,hX⟩
  obtain ⟨c,X,dc,kc,ex,full⟩ := cover
  obtain ⟨L,R,tl,tr,lr⟩ := commonStairs (zf h) G J vp vq dc kc ol eq.symm ex full
  obtain ⟨B,bs,bk,sup,coord⟩ := rebase vp vq ok e eq.symm
  have br : B.r = V.r := (congrArg PreExtender.Base.r sup).trans e.ambient
  have ek : B.κ = e.B.κ := congrArg PreExtender.Base.κ sup
  have dia : Diagram B.s B.r (fun x z => D.p i x = D.p a z) := by
    rw [bs,br]; exact diagram vp vq
  have cut : D.p i B.cut = D.p a B.κ := by rw [bk,ek,eq]
  have left := stairTower (B := B) G bs (bk.symm ▸ tl : Stair U B.cut L)
  have right := stairTower (B := e.B) J e.ground (e.cut.symm ▸ tr : Stair V e.B.cut R)
  have tr' : Tower (ChangeBase.supplier B) R := by rw [sup]; exact right
  obtain ⟨ag,fr,H,F,he,uses,sh,seeds⟩ := transferData dia cut coord left tr' lr
    (br.symm ▸ T) (bs.symm ▸ Z) sup e.E
  refine ⟨⟨B,br.trans vr,bs.trans ur,bk,sup,coord,ag,H,he,F,uses,fr,sh,seeds,L,R,left,right,
    fun j => ⟨lr j,?_,?_⟩,?_⟩⟩
  · rw [bs]; exact tl.tr j
  · rw [e.ground]; exact tr.tr j
  · rw [e.ground]; exact tr.start

end
end PC2D1.FND06.EvenBase
