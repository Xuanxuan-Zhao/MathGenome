import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.OddBase
open TypeRecords LiftData OddRound PreExtender ExtenderTruth ChangeBase FixedDelta
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u

/-- An external symmetry of the root can witness the comparison in Nice.
Only the moved ordinal needs to lie below the second support. -/
theorem smallerOfSymmetry {R S T : Iteration.Stage.{u}}
    {s : S.X → R.X} {t : T.X → R.X}
    (vs : View R S s) (vt : View R T t)
    (e : R.X ≃ R.X) (pres : ∀ x y, R.r (e x) (e y) ↔ R.r x y)
    {a : S.X} {b : T.X} (lt : R.r (e (s a)) (t b)) :
    Iteration.Smaller (S := S) (T := T) a b := by
  obtain ⟨c,hc,ec⟩ := (vt.members b _).mp lt
  have go (x : Below S.r a) : ∃ y : Below T.r c, t y.val = e (s x.val) := by
    obtain ⟨y,hy,ey⟩ := (vt.members c _).mp
      (show R.r (e (s x.val)) (t c) by rw [ec, pres, vs.mem]; exact x.property)
    exact ⟨⟨y,hy⟩,ey⟩
  choose f hf using go
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (vs.inj (e.injective ((hf x).symm.trans (eq ▸ hf y))))
    · intro y
      have hy := vt.mem.mpr y.property
      rw [ec, ← e.apply_symm_apply (t y.val), pres] at hy
      obtain ⟨x,hx,ex⟩ := (vs.members _ _).mp hy
      refine ⟨⟨x,hx⟩,Subtype.ext (vt.inj ?_)⟩
      rw [hf]; exact (congrArg e ex).trans (e.apply_symm_apply _)
  refine ⟨c,hc,Equiv.ofBijective f bij,fun x y => ?_⟩
  change _ ↔ T.r (f x).val (f y).val
  rw [← vt.mem, hf, hf, pres, vs.mem]

variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
    {n : ℕ} {D : Prefix W P n} {i a : ℕ} {U : World (D.t.M i).X}
    {V : World (D.t.M a).X} {τ : (D.t.M a).X} {E : Over U}

/-- Even just agreement on inputs precludes losing any parent subset of τ. -/
theorem Prepared.retains (p : Prepared D i a U V τ E) (Z : modelsZF W.r)
    (hi : i ≤ 2*n) (ha : a ≤ 2*n) (eq : D.p i E.B.κ = D.p a τ)
    (x : (D.t.M a).X) (sub : setIncl (D.t.M a).r x τ) :
    ∃ y, D.p i y = D.p a x := by
  let A : Set p.B.K := {j | p.B.s (ground j) x}
  have h : p.B.represented A := by
    refine ⟨x,?_,fun _ => Iff.rfl⟩
    rw [p.parent,p.cut]; exact sub
  obtain ⟨y,sy,mem⟩ := (p.agree A).mp h
  change ∀ z, p.B.r z y → p.B.r z p.B.κ at sy
  change ∀ j : p.B.K, p.B.s (ground j) x ↔ p.B.r j.val y at mem
  have link (j : p.B.K) : (D.t.M a).r (ground j) x ↔ (D.t.M i).r j.val y := by
    have m := mem j
    rw [p.parent] at m
    exact m.trans (Iff.of_eq (congrArg (fun r => r j.val y) p.supply))
  rw [p.supply] at sy
  have sa := D.view a ha
  have si := D.view i hi
  refine ⟨y,extSet Z ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨b,hb,rfl⟩ := (si.members y z).mp hz
    let j : p.B.K := ⟨b,by rw [p.supply]; exact sy b hb⟩
    exact (sa.members _ _).mpr ⟨ground j,(link j).mpr hb,p.coord j⟩
  · intro hz
    obtain ⟨b,hb,rfl⟩ := (sa.members x z).mp hz
    have cut := sa.mem.mpr (sub b hb)
    rw [← eq, ← p.critical] at cut
    obtain ⟨c,hc,ec⟩ := (si.members _ _).mp cut
    let j : p.B.K := ⟨c,by rw [p.supply]; exact hc⟩
    have ej : ground j = b := sa.inj ((p.coord j).trans ec)
    exact (si.members _ _).mpr ⟨c,(link j).mp (ej.symm ▸ hb),ec⟩

open DomainCopy
section
variable {X : Type u} [Nonempty X] {S : World X}
-- The internal image test and the seed test both describe membership in the same coded collapse.
theorem present_iff (Z : SetTheory.models S.r Core.ZFC) (e : Over S)
    (x : X) (sub : setIncl S.r x e.B.support) :
    Iteration.Present e.E.toShort x ↔ ∃ a b, Image S e a b ∧ S.r x b := by
  have zb : SetTheory.models e.B.r Core.ZFC := e.ambient.symm ▸ Z
  let ρ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  obtain ⟨N,j,c,real⟩ := D01_09c1.realizes (D01_09c3.baseOf e) zb e.E ρ
  obtain ⟨fr,build⟩ := classUltrapower (D01_09c3.baseOf e) zb e.E.toShort e.E.graph e.E.codes
  have L := (build ρ).1
  obtain ⟨f,i,hf,fi,_,_⟩ := L.embedding
  obtain ⟨I,hI⟩ := SeedOrdinal.seeds fr e.E.toShort ρ f i hf fi
  rw [D01_09c3.present Z real, ← D01_09c1.presentIff (fun _ h => zb _ (.inr h)) real hI
    (show setIncl e.B.r x e.B.support by rw [e.ambient]; exact sub)]
  constructor
  · rintro ⟨J,y,hJ,h⟩
    refine ⟨name _ _ y,?_⟩
    rintro ⟨_,z,rfl⟩
    refine (L.member z y).trans ((h z).trans ?_)
    refine exists_congr fun a => and_congr_right fun _ => ?_
    have eq : name e.E.toShort ρ (J,a) = name e.E.toShort ρ (I,a) := by
      rw [L.equal,eqIff fr]
      exact (bigTrue _).mono fun w _ => (hJ _).trans (hI.identity _).symm
    exact (L.equal z (J,a)).symm.trans (iff_of_eq (congrArg (name e.E.toShort ρ z = ·) eq))
  · rintro ⟨⟨_,y,rfl⟩,h⟩
    refine ⟨I,y,hI.identity,fun z => ?_⟩
    exact (L.member z y).symm.trans ((h (name _ _ z)).trans (exists_congr fun a => and_congr_right fun _ => L.equal z (I,a)))

theorem strength (Z : SetTheory.models S.r Core.ZFC) (e : Over S)
    (h : ExactStrength S e e.B.support) :
    Iteration.Missing e.E.toShort e.B.support ∧
      ∀ d, S.r d e.B.support → ¬ Iteration.Missing e.E.toShort d := by
  obtain ⟨o,low,x,sx,hx⟩ := h
  refine ⟨⟨x,by rw [e.ambient]; exact sx,fun h => hx ((present_iff Z e x sx).mp h)⟩,?_⟩
  rintro d hd ⟨y,sy,hy⟩
  rw [e.ambient] at sy
  exact hy ((present_iff Z e y (fun z hz => SeedOrdinal.transitive o _ hd _ (sy z hz))).mpr
    (low d hd y sy))
end
open D01_09c2 Reflection
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private byInj powerBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open FirstOrder.Language
set_option maxHeartbeats 1000000
section
variable {T : Iteration.Stage.{u}} {S : World T.X}

theorem inaccessible (Z : SetTheory.models S.r Core.ZFC) (e : S.r = T.r)
    {k} (h : Inacc S k) : Iteration.Inaccessible T k := by
  have F : modelsZF S.r := fun _ m => Z _ (.inr m)
  have ac := Z _ (.inl rfl)
  have dom := (TypeArchive.inaccDomain F h (numNat F 0)).1
  obtain ⟨ik,o,ho,so⟩ := TypeArchive.cardinalOfInacc h
  let _ := Core.interpret S.r
  unfold Inacc Core.stronglyInaccessible Core.uncountableRegular Core.satisfies at h
  simp only [Formula.realize_inf] at h
  have reg := ((cofinalRealize S.r (fun _ => k) () ()).2.2.mp h.1.1).2
  unfold Iteration.Inaccessible
  rw [← e]
  refine ⟨(ordinalRealize S.r (fun _ => k) ()).2.1.mpr ik.1,?_,?_,?_⟩
  · obtain ⟨w,hw,wk⟩ := dom.2.1
    exact ⟨w,(UP.omegaReal _).mp hw,wk⟩
  · intro d hd f gf b
    obtain ⟨z,hz,l⟩ := shortSequenceBound S.r F ac k o ik ho so reg d f hd gf
      (fun i y g => b i y ((gf.1.1 _).mpr ⟨_,g⟩) g)
    exact ⟨z,hz,fun i y _ => l i y⟩
  · rintro d hd ⟨f,g,b,j⟩
    obtain ⟨p,hp⟩ := power F d
    have ds := byInj F ac ik.1 hd (inclusionInjection F (show setIncl S.r d d from fun _ => id))
    obtain ⟨l,cl,hl⟩ := powerBound F ac (v := fun _ => k) (i := ()) h.2 ds (a := d) (p := p) hp
    have inj : injectsInto S.r k p := ⟨f,g,
      fun i y v => (hp _).mpr (b i y ((g.1.1 _).mpr ⟨_,v⟩) v),
      fun i j' y v w => j i j' y ((g.1.1 _).mpr ⟨_,v⟩) ((g.1.1 _).mpr ⟨_,w⟩) v w⟩
    exact ik.2 l hl (cantorBernstein S.r F k l
      (injectionTrans F inj (sizeInjections F cl.2.1).1) (inclusionInjection F (ik.1.1 _ hl)))

variable {p : T.X → M} (v : View (base W) T p) (e : S.r = T.r)
  (H : modelsZF W.r) (F : modelsZF S.r)
include v e H F in
-- Compare the rank graph on a transitive closure with the root rank function. Induction in the root uses the transported graph as a set parameter.
theorem absolute {x b} (o : IsOrdinal S.r b) :
    inV S x b ↔ inV W (p x) (p b) := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have A := hier S.r F Fin.elim0
  have B := hier W.r H Fin.elim0
  have ob := (ordinalRealize S.r (fun _ => b) ()).2.1.mp o
  obtain ⟨a,ha⟩ := (A.2.2.1 b ob).exists
  obtain ⟨c,hc⟩ := (B.2.2.1 (p b) (v.ord H (by rw [← e]; exact ob))).exists
  obtain ⟨i,hi⟩ := (A.1.1 x).exists
  rw [inVIff F A ha,inVIff H B hc,(A.2.2.2.1 _ _ ha).2.2.2.2.2 x i hi]
  obtain ⟨_,d,_,_,tr,xd,_⟩ := singletonClosure S.r F x
  obtain ⟨f,⟨_,fg⟩,_⟩ := exactGraph S.r F r Fin.elim0 d (fun y _ => A.1.1 y)
  have graph {y z} (h : graphValue S.r f y z) : graphValue W.r (p f) (p y) (p z) :=
    v.graph (by rw [← e]; exact h)
  have mem {y z} : W.r (p y) (p z) ↔ S.r y z := v.mem.trans (by rw [e])
  have agree : ∀ y z, graphValue W.r (p f) y z → instanceRel W.r r Fin.elim0 y z := by
    refine setInduction H ?_ ?_
    · apply D.all
      exact (dgraph (p f) (some ()) none).imp (drel r (some ()) none)
    intro y ih z hz
    obtain ⟨u,l,rfl,rfl,t⟩ := v.pull hz
    rw [← e] at t
    obtain ⟨ud,ul⟩ := (fg _ _).mp t
    obtain ⟨w,hw⟩ := (B.1.1 (p u)).exists
    suffices p l = w by rwa [this]
    apply extSet H
    intro m
    rw [(B.1.2 _ _ hw).2.1]
    constructor
    · intro h
      obtain ⟨s,sl,rfl⟩ := (v.members _ _).mp h
      rw [← e] at sl
      obtain ⟨j,ju,k,jk,sk⟩ := ((A.1.2 _ _ ul).2.1 s).mp sl
      exact ⟨_,mem.mpr ju,_,ih _ (mem.mpr ju) _ (graph ((fg _ _).mpr ⟨tr _ ud _ ju,jk⟩)),
        sk.imp mem.mpr (congrArg p)⟩
    · rintro ⟨j,ju,k,jk,mk⟩
      obtain ⟨s,su,rfl⟩ := (v.members _ _).mp ju
      rw [← e] at su
      obtain ⟨t',st⟩ := (A.1.1 s).exists
      have eq := (B.1.1 _).unique jk (ih _ ju _ (graph ((fg _ _).mpr ⟨tr _ ud _ su,st⟩)))
      subst k
      rcases mk with m'|rfl
      · obtain ⟨a',at',rfl⟩ := (v.members _ _).mp m'
        exact mem.mpr (((A.1.2 _ _ ul).2.1 _).mpr ⟨_,su,_,st,.inl (e.symm ▸ at')⟩)
      · exact mem.mpr (((A.1.2 _ _ ul).2.1 _).mpr ⟨_,su,_,st,.inr rfl⟩)
  rw [(B.2.2.2.1 _ _ hc).2.2.2.2.2 _ _ (agree _ _ (graph ((fg _ _).mpr ⟨xd,hi⟩)))]
  exact mem.symm
end

theorem smallSub (H : modelsZF W.r) {x b d : M} (o : isOrdSet W.r d) (bd : W.r b d)
    (h : ∀ y, W.r y x → inV W y b) : inV W x d := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  have ob := ordMember o bd
  obtain ⟨B,hB⟩ := (V.2.2.1 b ob).exists
  obtain ⟨D,hD⟩ := (V.2.2.1 d o).exists
  obtain ⟨i,hi⟩ := (V.1.1 x).exists
  have s := V.1.2 x i hi
  have sub := (s.2.2.2 b ob).mpr fun y hy j hj =>
    ((V.2.2.2.1 _ _ hB).2.2.2.2.2 y j hj).mp ((inVIff H V hB _).mp (h y hy))
  rw [inVIff H V hD,(V.2.2.2.1 _ _ hD).2.2.2.2.2 x i hi]
  rcases (ordinalComparison _ H i b s.1 ob).2.2.2.1.mp sub with l|rfl
  · exact o.1 _ bd _ l
  · exact bd

structure Levels {X : Type u} (S : World X) (b : X) (L : ℕ → X) : Prop where
  start : ∀ x, S.r x (L 0) ↔ inV S x b
  trans : ∀ n, DomainCopy.Trans S.r (L n)
  incl : Sub S.r b (L 0)
  pow : ∀ n x, S.r x (L (n+1)) ↔ Sub S.r x (L n)

theorem levels {X : Type u} [Nonempty X] {S : World X} (F : modelsZF S.r)
    {b} (o : IsOrdinal S.r b) : ∃ L, Levels S b L := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier S.r F Fin.elim0
  obtain ⟨B,hB⟩ := (V.2.2.1 b ((ordinalRealize S.r (fun _ => b) ()).2.1.mp o)).exists
  choose P hp using fun x => power F x
  let L : ℕ → X := Nat.rec B (fun _ y => P y)
  refine ⟨L,fun x => (inVIff F V hB x).symm,?_,fun x h =>
    (inVIff F V hB x).mp (ordinalInV F o h),fun n x => hp (L n) x⟩
  intro n
  induction n with
  | zero => exact (V.2.2.2.1 _ _ hB).1
  | succ n ih =>
    intro x hx y hy
    exact (hp (L n) y).mpr (ih y ((hp (L n) x).mp hx y hy))

section
variable {Q T : Iteration.Stage.{u}} {s : Q.X → M} {t : T.X → M}
  (v : View (base W) Q s) (w : View (base W) T t)
include v w in
theorem diagram : Diagram Q.r T.r (fun x y => s x = t y) := by
  constructor
  · intro a b c d ab cd
    exact ⟨fun h => w.inj (ab.symm.trans ((congrArg s h).trans cd)),
      fun h => v.inj (ab.trans ((congrArg t h).trans cd.symm))⟩
  · intro a b c d ab cd
    rw [← v.mem,← w.mem,ab,cd]
  · intro a b ab x h
    obtain ⟨y,_,e⟩ := (w.members b (s x)).mp (ab ▸ v.mem.mpr h)
    exact ⟨y,e.symm⟩
  · intro a b ab y h
    obtain ⟨x,_,e⟩ := (v.members a (t y)).mp (ab.symm ▸ w.mem.mpr h)
    exact ⟨x,e⟩

variable {R : World Q.X} {S : World T.X} (e : R.r = Q.r) (f : S.r = T.r)
    (H : modelsZF W.r) (F : modelsZF R.r) (G : modelsZF S.r)
    {a : Q.X} {b : T.X} (ab : s a = t b)
    {l h : M} (ol : isOrdSet W.r l) (oh : isOrdSet W.r h)
    (lt : W.r (s a) l) (lh : W.r l h)
    (lim : ∀ x, W.r x l → ∃ y, W.r x y ∧ W.r y l)
    (ov : ∀ x, inV W x h → ((∃ y, s y = x) ↔ ∃ z, t z = x))
include v w e f H F G ab ol oh lt lh lim ov in
-- Bound each finite level below the intervening limit. Overlap applies to every subset of the previous level, in either direction.
theorem commonLevels (oa : IsOrdinal R.r a) (ob : IsOrdinal S.r b)
    {L K} (A : Levels R a L) (B : Levels S b K) (n : ℕ) : s (L n) = t (K n) := by
  have sv (x y) : W.r (s x) (s y) ↔ R.r x y := v.mem.trans (by rw [e])
  have tw (x y) : W.r (t x) (t y) ↔ S.r x y := w.mem.trans (by rw [f])
  have desc (x : M) (n) : W.r x (s (L (n+1))) ↔
      (∃ y, s y = x) ∧ setIncl W.r x (s (L n)) := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (v.members _ _).mp hx
      rw [← e,A.pow] at hy
      refine ⟨⟨_,rfl⟩,fun z hz => ?_⟩
      obtain ⟨u,hu,rfl⟩ := (v.members _ _).mp hz
      exact (sv _ _).mpr (hy _ (e.symm ▸ hu))
    · rintro ⟨⟨y,rfl⟩,sub⟩
      exact (sv _ _).mpr ((A.pow _ _).mpr fun z hz => (sv _ _).mp (sub _ ((sv _ _).mpr hz)))
  have desc' (x : M) (n) : W.r x (t (K (n+1))) ↔
      (∃ y, t y = x) ∧ setIncl W.r x (t (K n)) := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (w.members _ _).mp hx
      rw [← f,B.pow] at hy
      refine ⟨⟨_,rfl⟩,fun z hz => ?_⟩
      obtain ⟨u,hu,rfl⟩ := (w.members _ _).mp hz
      exact (tw _ _).mpr (hy _ (f.symm ▸ hu))
    · rintro ⟨⟨y,rfl⟩,sub⟩
      exact (tw _ _).mpr ((B.pow _ _).mpr fun z hz => (tw _ _).mp (sub _ ((tw _ _).mpr hz)))
  have bound (j) : ∃ d, W.r d l ∧ ∀ x, W.r x (s (L j)) → inV W x d := by
    induction j with
    | zero =>
      refine ⟨_,lt,fun x hx => ?_⟩
      obtain ⟨y,_,rfl⟩ := (v.members _ _).mp hx
      exact (absolute v e H F oa).mp ((A.start _).mp ((sv _ _).mp hx))
    | succ j ih =>
      obtain ⟨d,dl,dv⟩ := ih
      obtain ⟨c,dc,cl⟩ := lim d dl
      exact ⟨c,cl,fun x hx => smallSub H (ordMember ol cl) dc
        (fun y hy => dv y (((desc x j).mp hx).2 y hy))⟩
  induction n with
  | zero =>
    apply extSet H
    intro x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := (v.members _ _).mp hx
      have sm := (absolute v e H F oa).mp ((A.start _).mp ((sv _ _).mp hx))
      obtain ⟨z,hz⟩ := (ov _ (inVMono H ((ordinalRealize W.r (fun _ => h) ()).2.1.mpr oh)
        (oh.1 _ lh _ lt) sm)).mp ⟨_,rfl⟩
      rw [← hz]
      exact (tw _ _).mpr ((B.start _).mpr ((absolute w f H G ob).mpr (by rwa [hz,← ab])))
    · intro hx
      obtain ⟨z,_,rfl⟩ := (w.members _ _).mp hx
      have sm := (absolute w f H G ob).mp ((B.start _).mp ((tw _ _).mp hx))
      rw [← ab] at sm
      obtain ⟨y,hy⟩ := (ov _ (inVMono H ((ordinalRealize W.r (fun _ => h) ()).2.1.mpr oh)
        (oh.1 _ lh _ lt) sm)).mpr ⟨_,rfl⟩
      rw [← hy]
      exact (sv _ _).mpr ((A.start _).mpr ((absolute v e H F oa).mpr (by rwa [hy])))
  | succ j ih =>
    apply extSet H
    intro x
    rw [desc,desc',← ih]
    refine and_congr_left fun sub => ov _ ?_
    obtain ⟨d,dl,dv⟩ := bound j
    exact smallSub H oh (oh.1 _ lh _ dl) (fun y hy => dv _ (sub y hy))
end

section
open ChangeBase.OrdCode
variable {X Y : Type u} {B : Base X Y}
  {R : Y → X → Prop} (d : Diagram B.s B.r R) (cut : R B.cut B.κ)
  (coord : ∀ i : B.K, R (ground i) i.val)

include d coord in
-- Move the two decoding projections as bounded functions. The parent then supplies Separation, Collection and Choice for these decoders.
theorem parentFragment [Nonempty Y] (Z : SetTheory.models B.s Core.ZFC)
    (U : Fragment (supplier B)) {K} (inc : Sub B.r B.κ K)
    (back : Common (B := supplier B) (C := B) (Equiv.refl _) (flip R) K) : Fragment B := by
  have project (m : Fin 2) : ∃ f : Fn B, ∀ t : Fin 2 → B.K,
      value f (B.small.pair (t 0) (t 1)) = ground (t m) := by
    obtain ⟨g,hg⟩ := proj U m
    have bounded : Within g K := by
      intro i
      obtain ⟨x,y,rfl⟩ := B.small.onto i
      have e : value g (B.small.pair x y) = (![x,y] m).val := hg ![x,y]
      rw [e]
      exact inc _ ((![x,y] m : B.K).property)
    obtain ⟨f,hf⟩ := back g bounded
    refine ⟨f,fun t => ?_⟩
    have r : R (value f (B.small.pair (t 0) (t 1))) (value g (B.small.pair (t 0) (t 1))) :=
      hf _
    exact (d.eq r (coord _)).mpr (hg t)
  obtain ⟨f,hf⟩ := project 0
  obtain ⟨g,hg⟩ := project 1
  have pres : Presents B.ground projections := by
    refine ⟨f.val,g.val,?_⟩
    intro x y z
    obtain ⟨a,rfl⟩ := B.identify.surjective x
    obtain ⟨b,rfl⟩ := B.identify.surjective y
    obtain ⟨i,rfl⟩ := B.identify.surjective z
    obtain ⟨l,k,rfl⟩ := B.small.onto i
    let _ := Core.interpret B.s
    unfold entry projections Core.truth
    rw [Formula.realize_inf,evalReal,evalReal,← B.samePair,B.identify.injective.eq_iff]
    change graphValue B.s f.val (ground (B.small.pair l k)) (ground a) ∧
      graphValue B.s g.val (ground (B.small.pair l k)) (ground b) ↔ _
    have p := readVal f (B.small.pair l k)
    have q := readVal g (B.small.pair l k)
    rw [show value f (B.small.pair l k) = ground l from hf ![l,k]] at p
    rw [show value g (B.small.pair l k) = ground k from hg ![l,k]] at q
    constructor
    · rintro ⟨u,v⟩
      have ea := (f.property.1.2 _ (B.identify _).property).unique u p
      have eb := (g.property.1.2 _ (B.identify _).property).unique v q
      rw [B.identify.injective (Subtype.ext ea),B.identify.injective (Subtype.ext eb)]
    · intro h
      obtain ⟨rfl,rfl⟩ := B.small.inj _ _ _ _ h
      exact ⟨p,q⟩
  have H : modelsZF B.s := fun _ h => Z _ (.inr h)
  have sep : Sep B.s B.cut := fun n p v =>
    (separationSemantics B.s p).mp (H _ (.inl (.inr ⟨n,p,rfl⟩))) B.cut v
  apply fragmentOfInstances (CopyCut.SegmentTruth.decoder sep pres)
  · intro k q v a _
    refine ⟨collectionScheme B.s H q v a,fun tot => ?_⟩
    obtain ⟨g,hg,w⟩ := Los.chooseGraph H (Z _ (.inl rfl)) q v tot
    refine ⟨g,hg,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (hg.1.2 i hi).exists
    exact ⟨y,hy,w i hi y hy⟩
  · exact fun k q => H _ (.inl (.inr ⟨k,_,rfl⟩))

include d cut coord in
theorem agreeOfLevels {L K} (A : Tower B L) (C : Tower (supplier B) K)
    (seg : ∀ n, R (L n) (K n)) : Agree B := by
  intro X
  constructor
  · rintro ⟨x,hx,m⟩
    obtain ⟨y,xy⟩ := d.left (seg 1) _ (A.power 0 x fun z hz => A.start z (hx z hz))
    refine ⟨y,?_,fun i => (m i).trans (d.mem (coord i) xy)⟩
    intro z hz
    obtain ⟨u,uz⟩ := d.right xy z hz
    exact (d.mem uz cut).mp (hx _ ((d.mem uz xy).mpr hz))
  · rintro ⟨y,hy,m⟩
    obtain ⟨x,xy⟩ := d.right (seg 1) _ (C.power 0 y fun z hz => C.start z (hy z hz))
    refine ⟨x,?_,fun i => (m i).trans (d.mem (coord i) xy).symm⟩
    intro z hz
    obtain ⟨u,zu⟩ := d.left xy z hz
    exact (d.mem zu cut).mpr (hy _ ((d.mem zu xy).mp hz))

end

section
variable {X Y : Type u} {r : Y → Y → Prop} {s : X → X → Prop} {R : Y → X → Prop}
theorem moveMax (d : Diagram r s R) {x y a b z} (h : R x a) (k : R y b)
    (m : Maximum r x y z) : ∃ c, R z c ∧ Maximum s a b c := by
  rcases m with ⟨rfl,t⟩|⟨rfl,t⟩
  · exact ⟨_,h,.inl ⟨rfl,t.imp (d.eq k h).mp (d.mem k h).mp⟩⟩
  · exact ⟨_,k,.inr ⟨rfl,(d.mem h k).mp t⟩⟩

theorem movePair (d : Diagram r s R) {x y a b l m p q}
    (h : R x a) (k : R y b) (u : R l p) (v : R m q)
    (e : PairBefore r x y l m) : PairBefore s a b p q := by
  obtain ⟨z,w,j,i,t⟩ := e
  obtain ⟨c,hc,mc⟩ := moveMax d h k j
  obtain ⟨f,hf,mf⟩ := moveMax d u v i
  refine ⟨c,f,mc,mf,?_⟩
  rwa [← d.mem hc hf,← d.eq hc hf,← d.mem h u,← d.eq h u,← d.mem k v]

theorem normalized (C : Base X X) (U : UniverseBase C) : supplier C = C := by
  rcases C with ⟨s,r,b,l,a,lt,c,g,h,t,inc,i,ord,pair,res⟩
  rcases U with ⟨e,f,m⟩
  change r = s at e
  change a = b at f
  subst r a
  have eq : i = Equiv.refl _ := Equiv.ext fun j => Subtype.ext (m j)
  subst i
  have q : c.pair = t.pair := funext fun x => funext fun y => pair x y
  cases c
  cases t
  cases q
  rfl

-- Transport just the ground coding along the matching ordinals, keeping the supplier coding unchanged.
theorem newBase (C : Base X X) (U : UniverseBase C) (d : Diagram r C.r R)
    {a} (o : IsOrdinal r a) (cut : R a C.κ) :
    ∃ B : Base X Y, supplier B = C ∧ B.s = r ∧ B.cut = a ∧
      ∀ i : B.K, R (ground i) i.val := by
  have total (i : C.K) : ∃ x : Below r a, R x.val i.val := by
    obtain ⟨x,h⟩ := d.right cut _ i.property
    exact ⟨⟨x,(d.mem h cut).mpr i.property⟩,h⟩
  choose f hf using total
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Subtype.ext ((d.eq (hf i) (hf j)).mp (congrArg Subtype.val e))
    · intro x
      obtain ⟨y,h⟩ := d.left cut _ x.property
      let j : C.K := ⟨y,(d.mem h cut).mp x.property⟩
      exact ⟨j,Subtype.ext ((d.eq (hf j) h).mpr rfl)⟩
  let i := Equiv.ofBijective f bij
  have hi (j : C.K) : R (i j).val j.val := hf j
  let t : Coding r a := {
    ord := o
    pair := fun x y => i (C.small.pair (i.symm x) (i.symm y))
    onto := by
      intro z
      obtain ⟨x,y,e⟩ := C.small.onto (i.symm z)
      exact ⟨i x,i y,by simp only [i.symm_apply_apply,e,i.apply_symm_apply]⟩
    inj := by
      intro x y z w e
      obtain ⟨h,k⟩ := C.small.inj _ _ _ _ (i.injective e)
      exact ⟨i.symm.injective h,i.symm.injective k⟩
    order := by
      intro x y z w
      rw [d.mem (hi _) (hi _),C.small.order]
      have h (x) : R x.val (i.symm x).val := by simpa using hi (i.symm x)
      exact ⟨movePair d.rev (h x) (h y) (h z) (h w),movePair d (h x) (h y) (h z) (h w)⟩ }
  let B : Base X Y := ⟨C.r,r,C.κ,C.support,a,C.lt,C.small,C.large,C.ambientCode,t,C.incl,i,
    fun x y => d.mem (hi x) (hi y),fun x y => by simp [t],C.restrictPair⟩
  exact ⟨B,normalized C U,rfl,rfl,hi⟩
end

theorem Levels.tower {X Y : Type u} {B : Base X Y} {S : World Y} {b L}
    (A : Levels S b L) (s : B.s = S.r) (c : B.cut = b) : Tower B L := by
  constructor
  · rw [s,c]; exact A.incl
  · rw [s]; exact fun n x hx => (A.pow n x).mpr (A.trans n x hx)
  · rw [s]; exact fun n x => (A.pow n x).mpr

theorem assemble (E : Over U) (B : Base (D.t.M i).X (D.t.M a).X)
    (eq : supplier B = E.B) (bs : B.s = V.r) (bc : B.cut = τ)
    (coord : ∀ j : B.K, D.p a (ground j) = D.p i j.val)
    (eu : U.r = (D.t.M i).r) (ev : V.r = (D.t.M a).r)
    (zu : SetTheory.models U.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (inc : Inacc U E.B.support) (ex : ExactStrength U E E.B.support)
    (d : Diagram V.r U.r (fun x y => D.p a x = D.p i y))
    (c : D.p a τ = D.p i E.B.κ)
    {L K} (A : Levels V τ L) (C : Levels U E.B.κ K)
    (seg : ∀ n, D.p a (L n) = D.p i (K n)) :
    Nonempty (Prepared D i a U V τ E) := by
  obtain ⟨miss,below⟩ := strength zu E ex
  have ia := inaccessible zu eu inc
  rcases E with ⟨E,er,es,ec,ei,F⟩
  change supplier B = E at eq
  subst E
  change B.r = U.r at er
  change Levels U B.κ K at C
  change D.p a τ = D.p i B.κ at c
  let R := fun x y => D.p a x = D.p i y
  have dg : Diagram B.s B.r R := by rw [bs,er]; exact d
  have cut : R B.cut B.κ := by rw [bc]; exact c
  have t := A.tower bs bc
  have u : Tower (supplier B) K := C.tower er rfl
  have ag := agreeOfLevels dg cut coord t u seg
  obtain ⟨G,use,_⟩ := ChangeBase.transfer ag F.toShort
  let sh : Shared G F.toShort R := {
    k := Equiv.refl _
    l := Equiv.refl _
    common := dg
    cut := cut
    coord := coord
    images := by
      intro X Y h a b
      have e : X.val = Y.val := by
        ext x
        obtain ⟨i,j,rfl⟩ := B.small.onto x
        exact h i j
      exact Iff.of_eq (congrArg (fun s => B.large.pair a b ∈ s) (use X Y e)) }
  have back : Common (B := supplier B) (C := B) (Equiv.refl _) (flip R) (K 1) :=
    fromGraphs (B := supplier B) (C := B) (R := flip R) dg.rev (Equiv.refl _) cut coord
      (fun g hg => dg.right (seg 4) _ (u.bound 1 g hg))
  have front : Common (B := B) (C := supplier B) (Equiv.refl _) R (L 1) :=
    fromGraphs (B := B) (C := supplier B) (R := R) dg (Equiv.refl _) cut coord
      (fun g hg => dg.left (seg 4) _ (t.bound 1 g hg))
  have fr := parentFragment dg coord (by rw [bs]; exact zv)
    (supplyingFragment (B := B) (by rw [er]; exact zu))
    (fun x hx => u.mono 0 x (u.start x hx)) back
  refine ⟨B,er.trans eu,bs.trans ev,bc,rfl,rfl,coord,ag,F,rfl,rfl,HEq.rfl,G,use,fr,ia,
    miss,?_,sh,fun _ => rfl,fun _ => rfl,L,K,t,u,?_,?_,?_,?_,?_,front,back⟩
  · rw [← eu]; exact below
  · intro j
    refine ⟨seg j,by rw [bs]; exact A.trans j,?_⟩
    change DomainCopy.Trans B.r _
    rw [er]; exact C.trans j
  · rw [bs]; exact A.start
  · change ∀ x, B.r x (K 0) ↔ inV U x B.κ
    rw [er]; exact C.start
  · rw [bs]; exact A.pow
  · change ∀ j x, B.r x (K (j+1)) ↔ Sub B.r x (K j)
    rw [er]; exact C.pow

theorem prepare : Expected.prepare.{u} := by
  intro M _ W P A _ n m mn D hD i a U V eu ev zu zv τ prior E eq _ _ _ _ inc ex
  have ai : a < i := by dsimp [a,i]; omega
  have va := D.view a ai.le
  have vi := D.view i le_rfl
  have z : SetTheory.models W.r Core.ZFC := by
    intro σ h
    have t := ChangeBase.elementaryFinite (D.elem i le_rfl) σ default
    rw [Subsingleton.elim (D.j i ∘ (default : Empty → M)) (default : Empty → (D.t.M i).X)] at t
    exact t.mpr (hD.1.zfc i le_rfl _ h)
  have H : modelsZF W.r := fun _ h => z _ (.inr h)
  have F : modelsZF V.r := fun _ h => zv _ (.inr h)
  have G : modelsZF U.r := fun _ h => zu _ (.inr h)
  obtain ⟨c,hc⟩ := (hD.2 a ai).mpr (by dsimp [a]; omega)
  obtain ⟨l,dl,tl,lh⟩ := prior c hc
  have o := (ordinalRealize V.r (fun _ => l) ()).2.1.mp dl.1
  have oa := (ordinalRealize V.r (fun _ => τ) ()).2.1.mpr (ordMember o tl)
  have ob : IsOrdinal U.r E.B.κ := by rw [← E.ambient]; exact E.B.small.ord
  have ol := va.ord H (a := l) (by rw [← ev]; exact o)
  have oh := va.ord H ((ordinalRealize _ (fun _ => c.B.support) ()).2.1.mp
    (hD.1.nice a c hc).1.1)
  have lim (x) (hx : W.r x (D.p a l)) : ∃ y, W.r x y ∧ W.r y (D.p a l) := by
    obtain ⟨y,hy,rfl⟩ := (va.members _ _).mp hx
    obtain ⟨b,yb,bl⟩ := dl.2.2 y (ev.symm ▸ hy)
    exact ⟨_,va.mem.mpr (ev ▸ yb),va.mem.mpr (ev ▸ bl)⟩
  have ov := PrefixAgreement.overlap W z D.t D.p hD.1 a c hc i ai le_rfl
  obtain ⟨L,hL⟩ := levels F oa
  obtain ⟨K,hK⟩ := levels G ob
  have seg := commonLevels va vi ev eu H F G eq.symm ol oh
    (va.mem.mpr (ev ▸ tl)) (va.mem.mpr (ev ▸ lh)) lim ov oa ob hL hK
  have d : Diagram V.r U.r (fun x y => D.p a x = D.p i y) := by
    rw [ev,eu]; exact diagram va vi
  obtain ⟨B,bE,bs,bc,coord⟩ := newBase E.B (D01_09c3.baseOf E)
    (show Diagram V.r E.B.r (fun x y => D.p a x = D.p i y) by rw [E.ambient]; exact d)
    oa eq.symm
  exact assemble E B bE bs bc coord eu ev zu zv inc ex d eq.symm hL hK seg
end PC2D1.FND06.OddBase
