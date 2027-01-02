import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut

open JointFoundations.FND02 Cardinal
namespace PC2D1.FND06.D01_09b1
open FiniteClosure PreExtender
universe u v t w z l m

theorem copying : copyingExpected.{u,v,t,w,z,l,m} := by
  intro M Q N P U B C π σ sq F E ρ G I δ D D' g h h' level agree ext r i c i' c'
    L L' f a k hf ha hk src levels inj
  obtain ⟨b,hb,hb',le,lower⟩ :=
    CopyCut.copyCut sq D D' h h' level agree ext L L' f a k hf ha hk src levels inj
  refine ⟨b,hb,hb',le,fun x hx => ?_⟩
  obtain ⟨y,e,moved⟩ := lower x hx
  exact ⟨⟨y,e⟩,fun y' e' => inj (e.symm.trans e') ▸ moved⟩

variable {S : Iteration.Stage.{u}}

private theorem rootClosure (Z : SetTheory.models S.r Core.ZFC)
    (wf : WellFounded S.r) (ext : Ext S) (small : SmallSets S) :
    ThroughContinuum S := by
  intro c hc α le
  obtain ⟨_,d,iso,hd,_⟩ := Mostowski.externalCollapse S.r wf ext
  have eq : c = d := funext (Mostowski.restriction S.r S.r wf id
    (fun _ _ => by simp) d c hd hc)
  have ic : Function.Injective c := eq.symm ▸ iso.2.2.1
  have bound (β : Ordinal.{u}) (h : β ≤ (𝔠 : Cardinal.{u}).ord) :
      β.toZFSet.card ≤ 𝔠 := by
    rw [Ordinal.card_toZFSet]
    exact (Ordinal.card_le_card h).trans_eq (card_ord _)
  have ords : ∀ β : Ordinal.{u}, β ≤ (𝔠 : Cardinal.{u}).ord → ∃ x, c x = β.toZFSet := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro h
      apply small c hc _ (bound β h)
      intro y hy
      obtain ⟨γ,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      exact ih γ lt (lt.le.trans h)
  obtain ⟨a,ha⟩ := ords α le
  refine ⟨a,ha,fun f => ?_⟩
  let F := fun i : Below S.r a => ZFSet.pair (c i.val) (c (f i))
  have size : #(Below S.r a) ≤ 𝔠 := by
    let e : Below S.r a → (α.toZFSet : ZFSet.{u}) :=
      fun i => ⟨c i.val,ha ▸ (memCollapse hc ic).mpr i.property⟩
    have inj : Function.Injective e := fun _ _ h => Subtype.ext (ic (congrArg Subtype.val h))
    have h := lift_mk_le'.mpr ⟨⟨e,inj⟩⟩
    rw [ZFSet.cardinalMk_coe_sort, lift_lift] at h
    exact (lift_le.mp h).trans (bound α le)
  have card : (ZFSet.range F).card ≤ 𝔠 := by
    have h : (ZFSet.range F).card ≤ #(Below S.r a) := by
      simpa using (ZFSet.lift_card_range_le (f := F))
    exact h.trans size
  have pairs := (pairingSemantics S.r).mp (Z _ (.inr (.inl (.inl (by simp)))))
  have inside : ∀ y ∈ ZFSet.range F, ∃ x, c x = y := by
    intro y hy
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
    obtain ⟨s,hs⟩ := pairs i.val i.val
    obtain ⟨p,hp⟩ := pairs i.val (f i)
    obtain ⟨q,hq⟩ := pairs s p
    exact ⟨q,(pairCollapse hc ic).mp ⟨s,hs,p,hp,hq⟩⟩
  obtain ⟨g,hg⟩ := small c hc _ card inside
  refine ⟨g,(graphCollapse hc ic).mpr ?_⟩
  intro z
  rw [hg,ZFSet.mem_range]
  exact exists_congr fun _ => eq_comm

theorem stages : stagesExpected.{u} := by
  intro D t nice marked Z wf small
  have ext : Ext (t.M 0) :=
    (extensionalitySemantics _).mp (Z _ (.inr (.inl (.inl (by simp)))))
  have cl := rootClosure Z wf ext small
  obtain ⟨_,c,iso,hc,_⟩ := Mostowski.externalCollapse _ wf ext
  obtain ⟨a,ha,L⟩ := cl c hc Ordinal.omega0 (by
    rw [← ord_aleph0,ord_le_ord]
    exact aleph0_le_continuum)
  exact FiniteClosure.stages t nice marked Z
    ⟨wf,ext,countableAtOmega hc iso.2.2.1 ext ha L⟩ cl

private theorem universeZFC : SetTheory.models V.{u}.r Core.ZFC := by
  let _ := Core.interpret (fun x y : ZFSet.{u} => x ∈ y)
  let _ : FirstOrder.Language.Theory.Model ZFSet.{u} Core.ZFC := ambientZFC
  intro σ h
  exact FirstOrder.Language.Theory.realize_sentence_of_mem Core.ZFC h (M := ZFSet.{u})

private theorem universeSmall : SmallSets V.{u} := by
  intro c hc z hz cover
  have : Small.{u} (↥z) := by
    apply small_of_lift_mk_le_lift (c := (𝔠 : Cardinal.{u}))
    rw [lift_continuum, lift_le_continuum, ZFSet.cardinalMk_coe_sort, lift_le_continuum]
    exact hz
  choose f hf using fun i : z => cover i.val i.property
  change (↥z → ZFSet.{u}) at f
  refine ⟨ZFSet.range f, ZFSet.ext fun b => ?_⟩
  refine (hc (ZFSet.range f) b).trans ?_
  change (∃ y, y ∈ ZFSet.range f ∧ c y = b) ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
    exact (hf i).symm ▸ i.property
  · exact fun hb => ⟨_, ZFSet.mem_range_self (f := f) ⟨b,hb⟩, hf ⟨b,hb⟩⟩

private theorem liftOrdinal {d : ZFSet.{u} → ZFSet.{u+1}}
    (hd : Mostowski.Images (fun x y => x ∈ y) d) (α : Ordinal.{u}) :
    d α.toZFSet = (Ordinal.lift.{u+1} α).toZFSet := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply ZFSet.ext
    intro b
    rw [hd, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨β,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact ⟨_,Ordinal.lift_lt.mpr lt,(ih β lt).symm⟩
    · rintro ⟨γ,hγ,rfl⟩
      obtain ⟨β,lt,rfl⟩ := Ordinal.lt_lift_iff.mp hγ
      exact ⟨_,Ordinal.mem_toZFSet_iff.mpr ⟨β,lt,rfl⟩,ih β lt⟩

private theorem imageInjective (wf : WellFounded S.r) (ext : Ext S)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) : Function.Injective c := by
  obtain ⟨_,d,iso,hd,_⟩ := Mostowski.externalCollapse S.r wf ext
  have eq : c = d := funext (Mostowski.restriction S.r S.r wf id
    (fun _ _ => by simp) d c hd hc)
  exact eq.symm ▸ iso.2.2.1

private theorem transfer {T : Iteration.Stage.{u+1}} (good : Good T)
    (cl : ThroughContinuum T) : AmbientGraphs.{u} T := by
  intro d c hd hc α bound g graph values
  have ic := imageInjective good.1 good.2.1 hc
  have inj : Function.Injective d := imageInjective (S := V.{u}) ZFSet.mem_wf
    (fun _ _ => ZFSet.ext) hd
  have le : Ordinal.lift.{u+1} α ≤ (𝔠 : Cardinal.{u+1}).ord := by
    have h := (Ordinal.lift_le.{u+1,u}).mpr bound
    rwa [lift_ord, lift_continuum] at h
  obtain ⟨a,ha,close⟩ := cl c hc _ le
  have eq := ha.trans (liftOrdinal hd α).symm
  have pre (i : Below T.r a) : ∃ j, j ∈ α.toZFSet ∧ d j = c i.val :=
    (hd _ _).mp (eq ▸ (memCollapse hc ic).mpr i.property)
  choose j hj ej using pre
  choose y hy using fun i => (graph.1.1 _).mp (hj i)
  choose f hf using fun i => values _ _ (hj i) (hy i)
  obtain ⟨h,H⟩ := close f
  refine ⟨h,ZFSet.ext fun z => ((graphCollapse hc ic (f := f)).mp H z).trans ?_⟩
  rw [hd]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp,pair⟩ := hy i
    refine ⟨p,hp,?_⟩
    rw [← ej i,hf]
    exact (pairCollapse (S := V.{u}) hd inj).mp pair
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,hx,b,pair⟩ := graph.2 p hp
    have mem : d x ∈ c a := by rw [eq,hd]; exact ⟨x,hx,rfl⟩
    obtain ⟨k,hk,ek⟩ := (hc _ _).mp mem
    let i : Below T.r a := ⟨k,hk⟩
    have ji : j i = x := inj ((ej i).trans ek)
    subst x
    have byval := (graph.1.2 _ hx).unique (show Core.graphValue _ g (j i) b from
      ⟨p,hp,pair⟩) (hy i)
    subst b
    refine ⟨i,?_⟩
    rw [← ej i,hf]
    exact (pairCollapse (S := V.{u}) hd inj).mp pair

theorem ambient : ambientExpected.{u} := by
  intro D t nice marked root n hn
  obtain ⟨Z,G,C⟩ := stages t nice marked
    (Eq.mpr (congrArg (fun S : Iteration.Stage => SetTheory.models S.r Core.ZFC) root) universeZFC)
    (by rw [root]; exact ZFSet.mem_wf) (by rw [root]; exact universeSmall) n hn
  exact ⟨Z,G,C,transfer G C⟩

namespace Internal
open Core Reflection DomainCopy ExtenderTruth ExtenderTruth.Codes ExtenderTruth.Ambient
open ChangeBase CopyCut
section
variable {U : Type m} [Nonempty U] {t : U → U → Prop}

private theorem minimal (Z : modelsZF t) (a : U) (P : U → Prop)
    (d : D t (fun s : Unit → U => P (s ()))) (ex : ∃ x, t x a ∧ P x) :
    ∃ x, t x a ∧ P x ∧ ∀ y, t y x → t y a → ¬ P y := by
  obtain ⟨n,p,v,h⟩ := one (P := P) d
  obtain ⟨b,hb⟩ := (separationSemantics t p).mp (Z _ (.inl (.inr ⟨n,p,rfl⟩))) a v
  have e (x) : t x b ↔ t x a ∧ P x := (hb x).trans (and_congr_right fun _ => h x)
  obtain ⟨x,hx,mn⟩ := (foundationSemantics t).mp (Z _ ((memZF _).mpr (by simp))) b
    (by simpa only [e] using ex)
  exact ⟨x,((e x).mp hx).1,((e x).mp hx).2,fun y hy ha hp => mn y hy ((e y).mpr ⟨ha,hp⟩)⟩

variable {M : Type u} {X : Type v} {r : M → M → Prop} {s : X → X → Prop}
    {i : M → U} {c : X → U} {A e g : M} {b : X} {n : Below r A → X}

omit [Nonempty U] in
private theorem diagram (L : Collapses r s t i c) (inj : Function.Injective i) :
    Diagram r t (fun x y => i x = y) := by
  constructor
  · rintro a _ x _ rfl rfl
    exact inj.eq_iff.symm
  · rintro a _ x _ rfl rfl
    rw [L.supplier]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,eh⟩ => inj eh ▸ h⟩
  · exact fun _ _ _ => ⟨_,rfl⟩
  · rintro x _ rfl z hz
    obtain ⟨a,_,ha⟩ := (L.supplier x z).mp hz
    exact ⟨a,ha⟩

private theorem minNames (Z : modelsZF t) (L : Collapses r s t i c)
    (H : Evaluation r A e s b n)
    (d : Def₂ t (fun x y => ∃ p : Below r A, i p.val = x ∧ c (n p) = y))
    (P : U → U → Prop) (dp : Def₂ t P) (ex : ∃ p, P (i p.val) (c (n p))) :
    ∃ p, P (i p.val) (c (n p)) ∧ ∀ q, s (n q) (n p) → ¬ P (i q.val) (c (n q)) := by
  let R := fun y => ∃ x, (∃ p : Below r A, i p.val = x ∧ c (n p) = y) ∧ P x y
  have mem (p) : t (c (n p)) (c b) :=
    (L.quotient _ _).mpr ⟨_,(H.range _).mpr ⟨p,rfl⟩,rfl⟩
  obtain ⟨p,hp⟩ := ex
  obtain ⟨_,_,⟨_,⟨p,rfl,rfl⟩,h⟩,mn⟩ := minimal Z (c b) R
    (by unfold R; apply D.ex; apply D.and; apply d; apply dp)
    ⟨_,mem p,_,⟨p,rfl,rfl⟩,hp⟩
  exact ⟨p,h,fun q hq h' => mn _ ((L.quotient _ _).mpr ⟨_,hq,rfl⟩) (mem q)
    ⟨_,⟨q,rfl,rfl⟩,h'⟩⟩

private theorem calculate [Nonempty M] (Z : modelsZF t) (L : Collapses r s t i c)
    (inj : Function.Injective i) (H : Evaluation r A e s b n)
    (d : Def₂ t (fun x y => ∃ p : Below r A, i p.val = x ∧ c (n p) = y))
    (z : SetTheory.models r Core.ZF) : ∃ g, Computes r A e g := by
  apply CopyCut.recursion z
  rintro a sub ⟨x,hx⟩
  have m (y) : r y a ↔ t (i y) (i a) := (diagram L inj).mem rfl rfl
  obtain ⟨p,hp,mn⟩ := minNames Z L H d (fun u _ => t u (i a))
    (fun x _ => memC _ x _) ⟨⟨x,sub x hx⟩,(m _).mp hx⟩
  exact ⟨_,(m _).mpr hp,fun y hy e' => mn ⟨y,sub y hy⟩ ((H.edges _ _).mp e') ((m _).mp hy)⟩

private theorem identify (Z : modelsZF t) (L : Collapses r s t i c)
    (inj : Function.Injective i) (H : Evaluation r A e s b n)
    (d : Def₂ t (fun x y => ∃ p : Below r A, i p.val = x ∧ c (n p) = y))
    (G : Computes r A e g) :
    ∀ p, ∀ y, graphValue r g p.val y → c (n p) = i y := by
  have Dm := diagram L inj
  have test (p : Below r A) (y) (hy : graphValue r g p.val y) :
      graphValue t (i g) (i p.val) (c (n p)) ↔ c (n p) = i y := by
    obtain ⟨_,_,rfl,rfl,h⟩ := Dm.val (x := p.val) (show i g = i g from rfl) hy
    exact ⟨fun v => ((Dm.graph rfl rfl G.1).1.2 _
      ((Dm.mem rfl rfl).mp p.property)).unique v h,fun eq => eq.symm ▸ h⟩
  intro p y hy
  by_contra bad
  obtain ⟨q,hq,mn⟩ := minNames Z L H d (fun x z => ¬ graphValue t (i g) x z)
    (fun x z => (graphC _ _ x z).neg) ⟨p,fun h => bad ((test p y hy).mp h)⟩
  obtain ⟨v,hv⟩ := (G.1.1.2 _ q.property).exists
  apply hq
  apply (test q v hv).mpr
  apply L.ext
  intro z
  rw [L.quotient,L.supplier]
  have ih (a) (ha : s (n a) (n q)) := Classical.byContradiction (mn a ha)
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := H.closed q x hx
    obtain ⟨w,hw⟩ := (G.1.1.2 _ a.property).exists
    exact ⟨_,(G.2 _ q.property v hv _).mpr ⟨_,a.property,(H.edges _ _).mpr hx,hw⟩,
      ((test a w hw).mp (ih a hx)).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,ha,l,k⟩ := (G.2 _ q.property v hv _).mp hw
    have h := (H.edges ⟨a,ha⟩ q).mp l
    exact ⟨_,h,(test _ _ k).mp (ih _ h)⟩
end

section
variable {M : Type u} {Q : Type v} {B : Base M Q}
  {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
  {U : Type m} [Nonempty U] {t : U → U → Prop}
  {i : M → U} {c : Ult F ρ → U}

private theorem supportPoint (Z : modelsZF t) (D : Data F E ρ)
    (L : Collapses B.r (edge F ρ) t i c) (_inj : Function.Injective i)
    (C : Coded D t i c) :
    ∃ b, c b = i B.support ∧ (b = D.j B.cut ∨ edge F ρ b (D.j B.cut)) := by
  obtain ⟨I,H⟩ := SeedOrdinal.seeds D.groundFragment F ρ D.c D.j D.constant D.image
  let seed := fun a : B.Lg => name F ρ (I,a)
  let top := D.j B.cut
  let s := edge F ρ
  let _ : Nonempty (Ult F ρ) := ⟨top⟩
  have ord : isOrdSet s top := (ordinalRealize s (fun _ => top) ()).2.1.mp H.height.1
  have fix (a : B.Lg) : c (seed a) = i a.val := by
    let R := fun x y => ∃ b : B.Lg, i b.val = x ∧ c (seed b) = y
    have d : Def₂ t R := C.seeds I H.identity
    have m (b : B.Lg) : t (i b.val) (i B.support) :=
      (L.supplier _ _).mpr ⟨_,b.property,rfl⟩
    by_contra fail
    obtain ⟨_,_,⟨_,⟨b,rfl,rfl⟩,bad⟩,mn⟩ := minimal Z (i B.support)
      (fun x => ∃ y, R x y ∧ ¬ y = x)
      (by apply Reflection.D.ex; apply Reflection.D.and; apply d; apply Reflection.D.neg; apply eqD)
      ⟨_,m a,_,⟨a,rfl,rfl⟩,fail⟩
    have ih (d : B.Lg) (h : B.r d.val b.val) : c (seed d) = i d.val := by
      by_contra ne
      exact mn _ ((L.supplier _ _).mpr ⟨_,h,rfl⟩) (m d) ⟨_,⟨d,rfl,rfl⟩,ne⟩
    apply bad
    apply L.ext
    intro z
    rw [L.quotient,L.supplier]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (H.initial b x).mp hx
      exact ⟨_,hd,(ih d hd).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let d : B.Lg := ⟨x,SeedOrdinal.transitive B.large.ord _ b.property x hx⟩
      exact ⟨_,(H.initial b _).mpr ⟨d,hx,rfl⟩,ih d hx⟩
  have sub : setIncl t (i B.support) (c top) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (L.supplier _ _).mp hz
    exact (L.quotient _ _).mpr ⟨_,H.height.2 ⟨x,hx⟩,fix _⟩
  by_cases ex : ∃ z, t z (c top) ∧ ¬ t z (i B.support)
  · obtain ⟨z,hz,miss,mn⟩ := minimal Z (c top) (fun z => ¬ t z (i B.support))
      (memC _ () _).neg ex
    obtain ⟨b,hb,rfl⟩ := (L.quotient _ _).mp hz
    refine ⟨b,L.ext _ _ ?_,.inr hb⟩
    intro y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := (L.quotient _ _).mp hy
      exact Classical.byContradiction (mn _ hy ((L.quotient _ _).mpr
        ⟨_,ord.1 _ hb _ ha,rfl⟩))
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (L.supplier _ _).mp hy
      let a : B.Lg := ⟨x,hx⟩
      rw [← show c (seed a) = i x from fix a]
      have excluded (d) (h : b = seed d) : False := by
        apply miss
        rw [h,fix]
        exact (L.supplier _ _).mpr ⟨_,d.property,rfl⟩
      rcases ord.2.2.2.1 _ (H.height.2 a) b hb with he|lt|gt
      · exact (excluded a he.symm).elim
      · exact (L.quotient _ _).mpr ⟨_,lt,rfl⟩
      · obtain ⟨d,_,h⟩ := (H.initial a b).mp gt
        exact (excluded d h).elim
  · exact ⟨top,L.ext _ _ (fun z => ⟨fun hz => Classical.byContradiction
      (fun h => ex ⟨z,hz,h⟩),sub z⟩),.inl rfl⟩
end

theorem copy : copyExpected.{u,v,t,w,z,l,m} := by
  intro M Q N P U B C π σ sq F E ρ G I δ D D' g eg ig level agree ext t i c i' c'
  let _ : Nonempty U := ⟨i B.κ⟩
  intro Z L L' inj inj' code code' f a k hf ha hk src
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  have z : modelsZF t := fun φ h => Z φ (.inr h)
  have available : Available E (D.W 1) := by
    rcases src with h|h
    · have base : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
      obtain ⟨A,e,r⟩ := CopyCut.raw base h E g eg (D.W 1)
      obtain ⟨n,H,read⟩ := evaluate D.shared D.groundFragment D.supplierFragment D.V D.W
        D.left D.right D.common (pairsOfSupport sq.supply) A e r ρ D.c D.j D.constant D.image
      exact ⟨A,e,r,calculate z L inj H (code.raw A e r n read) h⟩
    · exact h
  obtain ⟨A,e,r,h,hg⟩ := available
  have r' := (moveRaw sq eg ig _ _ _).mp r
  rw [level] at r'
  obtain ⟨n,H,read⟩ := evaluate D.shared D.groundFragment D.supplierFragment D.V D.W
    D.left D.right D.common (pairsOfSupport sq.supply) A e r ρ D.c D.j D.constant D.image
  obtain ⟨n',H',read'⟩ := evaluate D'.shared D'.groundFragment D'.supplierFragment D'.V D'.W
    D'.left D'.right D'.common (pairsOfSupport sq.supply') _ _ r' δ D'.c D'.j D'.constant D'.image
  have srcVal := identify z L inj H (code.raw A e r n read) hg
  have tgtVal := identify z L' inj' H' (code'.raw _ _ r' n' read')
    (transport sq.right ext A e h hg).1
  have comp (p : Below B.r A) (hp : C.r (σ p.val) (σ A)) :
      k (n p) = n' ⟨σ p.val,hp⟩ := by
    obtain ⟨⟨q,b⟩,pair,small⟩ := (r.domain _).mp p.property
    have bound := D.right.bound 1 q small
    obtain ⟨x,rel⟩ := D.shared.common.right (D.common 4).related _ bound
    let X : Fn B := ⟨x,D.shared.common.rev.graph rel D.shared.cut q.property⟩
    obtain ⟨b,rfl⟩ := D.shared.l.surjective b
    rw [read X b p _ rel pair,hk]
    symm
    refine read' _ _ _ (σ q.val) ?_ ?_
    · rw [hf]
      exact agree _ _ rel ((D.shared.common.mem rel (D.common 4).related).mpr bound)
    · rw [D'.seed,ha,← D.seed b]
      let v := ![q.val,(D.shared.l b).val,p.val]
      exact (graphFormulas C.r (σ ∘ v) 0 1 2).1.mp
        ((sq.right (Core.pair 0 1 2) v).mp ((graphFormulas B.r v 0 1 2).1.mpr pair))
  have all (x) (hx : edge F ρ x (D.j (D.V 1))) :
      (∃ y, c x = i y) ∧ ∀ y, c x = i y → c' (k x) = i' (σ y) := by
    obtain ⟨p,rfl⟩ := (H.range _).mp hx
    obtain ⟨y,hy⟩ := (hg.1.1.2 _ p.property).exists
    have val := srcVal p y hy
    refine ⟨⟨y,val⟩,fun w hw => ?_⟩
    have hp : C.r (σ p.val) (σ A) := (sq.right (Core.mem (0 : Fin 2) 1) ![p.val,A]).mp p.property
    rw [← inj (val.symm.trans hw),comp p hp]
    let v := ![h,p.val,y]
    exact tgtVal _ _ ((graphFormulas C.r (σ ∘ v) 0 1 2).2.1.mp
      ((sq.right (Core.eval 0 1 2) v).mp ((graphFormulas B.r v 0 1 2).2.1.mpr hy)))
  obtain ⟨b,hb,le⟩ := supportPoint z D L inj code
  have top : edge F ρ (D.j B.cut) (D.j (D.V 1)) := by
    let a₀ : B.Lg := ⟨B.κ,B.lt⟩
    rw [D.image _ a₀,D.image (D.V 1) a₀,member D.groundFragment,memIff D.groundFragment]
    apply (bigTrue F).mono
    intro w _
    change B.s (value (D.c B.cut) (w a₀)) (value (D.c (D.V 1)) (w a₀))
    rw [D.constant,D.constant]
    exact D.left.power 0 _ D.left.start
  have inside : edge F ρ b (D.j (D.V 1)) := by
    rcases le with rfl|lt
    · exact top
    obtain ⟨p,he⟩ := (H.range _).mp top
    exact (H.range _).mpr (H.closed p b (he.symm ▸ lt))
  exact ⟨b,hb,(all b inside).2 _ hb,le,all⟩

open Iteration
section
variable {U : Type u} [Nonempty U] {E : U → U → Prop}
  {S P T : Stage.{u}}

theorem root (Z : modelsZF E) (p : Chart E S) (onto : Function.Surjective p.code)
    (rel : ∀ x y, S.r x y ↔ E (p.code x) (p.code y)) : Founded p ∧ Closed p := by
  constructor
  · rintro d _ ⟨x,hx⟩
    obtain ⟨y,hy,mn⟩ := (foundationSemantics E).mp (Z _ ((memZF _).mpr (by simp))) d ⟨_,hx⟩
    obtain ⟨z,rfl⟩ := onto y
    exact ⟨z,hy,fun w hw hwz => mn _ ((rel _ _).mp hwz) hw⟩
  have F : Diagram S.r E (fun x y => p.code x = y) := by
    constructor
    · rintro x _ y _ rfl rfl
      exact p.inj.eq_iff.symm
    · rintro x _ y _ rfl rfl
      exact rel x y
    · exact fun _ _ _ => ⟨_,rfl⟩
    · exact fun _ y _ => onto y
  intro a len
  obtain ⟨b,rfl⟩ := onto a
  let i : Below S.r b → Below E (p.code b) :=
    fun x => ⟨_,(rel _ _).mp x.property⟩
  have bij : Function.Bijective i := by
    refine ⟨fun _ _ h => Subtype.ext (p.inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨⟨_,(rel _ _).mpr hy⟩,rfl⟩
  let e := (Equiv.ofBijective i bij).symm
  have ev (x) : p.code (e x).val = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  refine ⟨b,fun x hx y hy => (rel _ _).mpr (len.1.1 _ ((rel _ _).mp hx) _ ((rel _ _).mp hy)),e,fun x y => by rw [rel,ev,ev],?_,?_⟩
  · obtain ⟨g,hg,h⟩ := Codes.restriction Z (S := Eq) (fun x y => eqD _ x y) (p.code b)
      (fun x _ => ⟨x,rfl,fun _ he => he.symm⟩)
    exact ⟨g,hg,fun x => (h _ _).mpr ⟨x.property,(ev x).symm⟩⟩
  intro g hg f hf
  obtain ⟨h,rfl⟩ := onto g
  refine ⟨h,F.rev.graph rfl rfl hg,fun x => ?_⟩
  obtain ⟨u,v,hu,hv,hval⟩ := F.rev.val rfl (hf x)
  have he : u = (e x).val := p.inj (hu.trans (ev x).symm)
  rwa [← he,← p.inj hv]

def Listed (E : U → U → Prop) (a : U) (xs : Below E a → U) :=
  ∃ g, graphOn E g a ∧ ∀ x, graphValue E g x.val (xs x)

theorem Listed.map {a : U} {xs ys : Below E a → U} (h : Listed E a xs)
    (Z : modelsZF E) {R : U → U → Prop} (d : Def₂ E R)
    (ev : ∀ x y, R (xs x) y ↔ ys x = y) : Listed E a ys := by
  obtain ⟨g,hg,hx⟩ := h
  let F := fun i y => ∃ z, graphValue E g i z ∧ R z y
  have df : Def₂ E F := by
    intro α i y
    unfold F
    apply D.ex
    apply D.and
    · apply graphC
    · apply d
  have e (x : Below E a) (y) : F x.val y ↔ ys x = y := by
    constructor
    · rintro ⟨z,hz,r⟩
      rw [(hg.1.2 _ x.property).unique hz (hx x)] at r
      exact (ev x y).mp r
    · exact fun h' => ⟨_,hx x,(ev x y).mpr h'⟩
  obtain ⟨f,hf,v⟩ := Codes.restriction Z df a (fun i hi =>
    ⟨_,(e ⟨i,hi⟩ _).mpr rfl,fun y hy => ((e ⟨i,hi⟩ y).mp hy).symm⟩)
  exact ⟨f,hf,fun x => (v _ _).mpr ⟨x.property,(e x _).mpr rfl⟩⟩

theorem changeChart (Z : modelsZF E) (p q : Chart E S)
    (d : Def₂ E (fun x y => ∃ a, p.code a = x ∧ q.code a = y))
    (good : Founded p ∧ Closed p) : Founded q ∧ Closed q := by
  have rev : Def₂ E (fun y x => ∃ a, p.code a = x ∧ q.code a = y) := fun y x => d x y
  constructor
  · rintro b cover ⟨x,hx⟩
    obtain ⟨f,hf,v⟩ := Codes.restriction Z (S := fun y x => ∃ a, p.code a = x ∧ q.code a = y) rev b (by
      intro y hy
      obtain ⟨z,rfl⟩ := cover y hy
      refine ⟨_,⟨z,rfl,rfl⟩,?_⟩
      rintro _ ⟨w,rfl,he⟩
      rw [q.inj he])
    obtain ⟨a,ha⟩ := (existsRange E Z f).exists
    have h (y) : E y a ↔ ∃ z, p.code z = y ∧ E (q.code z) b := by
      rw [ha]
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨hb,z,hz,rfl⟩ := (v _ _).mp hi
        exact ⟨z,hz,hb⟩
      · rintro ⟨z,rfl,hz⟩
        exact ⟨_,(v _ _).mpr ⟨hz,z,rfl,rfl⟩⟩
    have m (z) : E (p.code z) a ↔ E (q.code z) b := by
      rw [h]
      exact ⟨fun ⟨w,hw,t⟩ => p.inj hw ▸ t,fun t => ⟨z,rfl,t⟩⟩
    obtain ⟨y,hy,mn⟩ := good.1 a (fun z hz => by
      obtain ⟨w,hw,_⟩ := (h z).mp hz
      exact ⟨w,hw⟩) ⟨x,(m x).mpr hx⟩
    exact ⟨y,(m y).mp hy,fun z hz => mn z ((m z).mpr hz)⟩
  · intro a ha
    obtain ⟨b,tr,e,rel,idx,cl⟩ := good.2 a ha
    refine ⟨b,tr,e,rel,Listed.map (xs := fun x => p.code (e x).val) (R := fun x y => ∃ a, p.code a = x ∧ q.code a = y) idx Z d ?_,?_⟩
    · intro x y
      exact ⟨fun ⟨z,hz,hy⟩ => p.inj hz ▸ hy,fun h => ⟨_,rfl,h⟩⟩
    intro g hg f hf
    have l : Listed E a (fun x => q.code (f x)) := ⟨g,hg,hf⟩
    obtain ⟨u,hu,vu⟩ := l.map (R := fun y x => ∃ a, p.code a = x ∧ q.code a = y) (ys := fun x => p.code (f x)) Z rev
      (fun x y => ⟨fun ⟨z,hy,hz⟩ => q.inj hz ▸ hy,fun h => ⟨_,h,rfl⟩⟩)
    exact cl u hu f vu
end
section
open private dcReal SerialOn Path from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {S : Stage.{u}}

theorem omegaLength (Z : SetTheory.models E Core.ZFC) {o} (ho : Omega.leastInductive E o) :
    Length E o := by
  have h : modelsZF E := fun φ h => Z φ (.inr h)
  have ord : isOrdSet E o := by
    obtain ⟨tr,facts⟩ := omegaOrder E h o ho
    refine ⟨tr,?_,fun x hx => (facts x hx).2.1,?_,?_⟩
    · intro a _ ne
      obtain ⟨x,hx,mn⟩ := (foundationSemantics E).mp (h _ ((memZF _).mpr (by simp))) a ne
      exact ⟨x,hx,fun y hy hyx => mn y hyx hy⟩
    · intro x hx y hy
      rcases (facts y hy).2.2.2.1 x hx with l|e|l
      · exact .inr (.inl l)
      · exact .inl e
      · exact .inr (.inr l)
    · exact fun x _ y _ z hz hxy => (facts z hz).1 y hxy.2 x hxy.1
  obtain ⟨b,hb⟩ := (powerSetSemantics E).mp (h _ ((memZF _).mpr (by simp))) o
  obtain ⟨k,⟨hk,_⟩,_⟩ := cardinalExists E h (Z _ (.inl rfl)) b
  refine ⟨ord,o,b,k,ho,hb,hk,?_⟩
  rcases (ordinalComparison E h o k ord hk.1).1 with lt|he|gt
  · exact .inr lt
  · exact .inl he
  · exact ((cantorPower E h o b hb).2.1
      (injectionTrans h (sizeInjections h hk.2.1).1 (inclusionInjection h (ord.1 _ gt)))).elim

theorem selectGraph (Z : SetTheory.models E Core.ZFC) (a : U) (R : U → U → Prop)
    (d : Def₂ E R) (ex : ∀ x, E x a → ∃ y, R x y) :
    ∃ g, graphOn E g a ∧ ∀ x, E x a → ∃ y, graphValue E g x y ∧ R x y := by
  let V : Stage := ⟨U,inferInstance,E⟩
  have ext : Ext V := (extensionalitySemantics E).mp (Z _ (.inr (.inl (.inl (by simp)))))
  exact Local.choose (Local.opsOf ext (localOfZFC (S := V) Z a)) (R := R) d ex

theorem foundedOfClosed (Z : SetTheory.models E Core.ZFC) (p : Chart E S)
    (zs : SetTheory.models S.r Core.ZFC) (cl : Closed p) : Founded p := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have hs : modelsZF S.r := fun φ h => zs φ (.inr h)
  rintro d cov ⟨x,hx⟩
  by_contra fail
  let R := fun a b => E b d ∧ ∃ v w, p.code v = b ∧ p.code w = a ∧ S.r v w
  obtain ⟨g,hg,sel⟩ := selectGraph Z d R (by
    intro α i j
    exact (memC E j d).and (p.mem j i)) (by
      intro a ha
      obtain ⟨w,rfl⟩ := cov a ha
      by_contra none
      exact fail ⟨w,ha,fun v hv h => none ⟨_,hv,v,w,rfl,rfl,h⟩⟩)
  have step (a b) (v : graphValue E g a b) : R a b := by
    have ha := (hg.1.1 a).mpr ⟨_,v⟩
    obtain ⟨z,hz,t⟩ := sel a ha
    exact (hg.1.2 _ ha).unique hz v ▸ t
  have serial : SerialOn E d g := by
    refine ⟨?_,fun a ha => by
      obtain ⟨b,hb,h⟩ := sel a ha
      exact ⟨b,h.1,hb⟩⟩
    intro z hz
    obtain ⟨a,ha,b,hb⟩ := hg.2 _ hz
    exact ⟨a,ha,b,(step a b ⟨_,hz,hb⟩).1,hb⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨l,hl,_,path⟩ := dcReal.mp (acImpliesDC E H (Z _ (.inl rfl))) o ho d g
    ⟨⟨_,hx⟩,serial⟩ _ hx
  have each (a : Below E o) : ∃ y, graphValue E l a.val (p.code y) := by
    obtain ⟨_,_,_,u,hu,_,_,v,_⟩ := path _ a.property
    obtain ⟨y,rfl⟩ := cov _ hu
    exact ⟨_,v⟩
  choose f hf using each
  obtain ⟨b,_,e,_,_,all⟩ := cl o (omegaLength Z ho)
  obtain ⟨r,hr,vr⟩ := all l hl f hf
  obtain ⟨a,ha⟩ := (existsRange S.r hs r).exists
  have mem (j) : S.r (f j) a := (ha _).mpr ⟨_,vr j⟩
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨y,hy,mn⟩ := (foundationSemantics S.r).mp (hs _ ((memZF _).mpr (by simp))) a
    ⟨_,mem ⟨z,hz⟩⟩
  obtain ⟨i,hi⟩ := (ha y).mp hy
  obtain ⟨j,hj⟩ := e.surjective ⟨i,(hr.1.1 _).mpr ⟨y,hi⟩⟩
  have ey : f j = y := (hr.1.2 _ (e j).property).unique (vr j) (by rw [hj]; exact hi)
  obtain ⟨m,hm,_,v,_,w,_,hv,hw,edge⟩ := path _ j.property
  let k : Below E o := ⟨m,hm⟩
  obtain ⟨_,u,t,hu,ht,lt⟩ := step v w edge
  have eu := p.inj (hu.trans ((hl.1.2 _ hm).unique hw (hf k)))
  have et := p.inj (ht.trans ((hl.1.2 _ j.property).unique hv (hf j)))
  rw [eu,et,ey] at lt
  exact mn _ lt (mem k)
end
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private homogeneous twoPoints realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

variable {U : Type u} [Nonempty U] {E : U → U → Prop} {S P T : Stage.{u}}

structure View (p : Chart E S) (a : U) where
  b : S.X
  tr : Core.transSet S.r b
  e : Below E a ≃ Below S.r b
  rel : ∀ x y, E x.val y.val ↔ S.r (e x).val (e y).val
  idx : Listed E a (fun x => p.code (e x).val)
  lists : ∀ f : Below E a → S.X, Listed E a (fun x => p.code (f x)) →
    ∃ h, graphOn S.r h b ∧ ∀ x, graphValue S.r h (e x).val (f x)

theorem view {p : Chart E S} (cl : Closed p) (a) (l : Length E a) : Nonempty (View p a) := by
  obtain ⟨b,tr,e,r,i,h⟩ := cl a l
  exact ⟨b,tr,e,r,i,fun f ⟨g,hg,hf⟩ => h g hg f hf⟩

namespace View
variable {p : Chart E S} {a : U} (v : View p a)

theorem ord (Z : modelsZF S.r) (o : isOrdSet E a) : isOrdSet S.r v.b := by
  refine ⟨v.tr,?_,fun x _ => noSelf Z x,?_,?_⟩
  · intro c _ ne
    obtain ⟨x,hx,mn⟩ := (foundationSemantics _).mp (Z _ ((memZF _).mpr (by simp))) c ne
    exact ⟨x,hx,fun y hy hyx => mn y hyx hy⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := v.e.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := v.e.surjective ⟨y,hy⟩
    have t : (v.e i).val = (v.e j).val ∨ S.r (v.e i).val (v.e j).val ∨ S.r (v.e j).val (v.e i).val := by
      rw [← v.rel,← v.rel]
      exact (o.2.2.2.1 _ i.property _ j.property).imp
        (fun h => congrArg Subtype.val (congrArg v.e (Subtype.ext h))) id
    rwa [hi,hj] at t
  · intro x hx y hy z hz h
    obtain ⟨i,hi⟩ := v.e.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := v.e.surjective ⟨y,hy⟩
    obtain ⟨k,hk⟩ := v.e.surjective ⟨z,hz⟩
    have t := (v.rel i k).mp (o.2.2.2.2 _ i.property _ j.property _ k.property
      ⟨(v.rel i j).mpr (by rw [hi,hj]; exact h.1),(v.rel j k).mpr (by rw [hj,hk]; exact h.2)⟩)
    rwa [hi,hk] at t

theorem back (x : Below E a) {z} (hz : S.r z (v.e x).val) :
    ∃ y, E y.val x.val ∧ (v.e y).val = z := by
  obtain ⟨y,hy⟩ := v.e.surjective ⟨z,v.tr _ (v.e x).property _ hz⟩
  exact ⟨y,(v.rel y x).mpr (by rw [hy];exact hz),congrArg Subtype.val hy⟩

theorem omegaBound (Z : modelsZF E) (zs : modelsZF S.r) (ho : Omega.leastInductive E a)
    {w} (hw : Omega.leastInductive S.r w) : setIncl S.r v.b w := by
  obtain ⟨g,hg,vg⟩ := v.idx
  let R := fun i => ¬ ∃ z y, graphValue E g i z ∧ y = p.code w ∧
    (∃ b c, p.code b = z ∧ p.code c = y ∧ S.r b c)
  have dr : D E (fun s : Unit → U => R (s ())) := by
    unfold R
    repeat' first | apply p.mem | apply graphC | apply Local.eqC (S := (⟨U,inferInstance,E⟩ : Stage)) | apply D.ex | apply D.and | apply D.neg
  have iff' (i : Below E a) : R i.val ↔ ¬ S.r (v.e i).val w := by
    apply not_congr
    constructor
    · rintro ⟨z,_,hz,rfl,b,c,hb,hc,h⟩
      rw [p.inj (hb.trans ((hg.1.2 _ i.property).unique hz (vg i))),p.inj hc] at h
      exact h
    · exact fun h => ⟨_,_,vg i,rfl,_,_,rfl,rfl,h⟩
  intro x hx
  obtain ⟨j,hj⟩ := v.e.surjective ⟨x,hx⟩
  by_contra fail
  obtain ⟨i,hi,bad,mn⟩ := minimal Z a R dr ⟨_,j.property,(iff' j).mpr (by rw [hj];exact fail)⟩
  let k : Below E a := ⟨i,hi⟩
  apply (iff' k).mp bad
  have ext := (extensionalitySemantics _).mp (zs _ ((memZF _).mpr (by simp)))
  rcases ((omegaOrder _ Z a ho).2 i hi).2.2.1 with empty|⟨l,hl,next⟩
  · obtain ⟨z,hz,h⟩ := hw.1.1
    have e : (v.e k).val = z := by
      apply ext
      intro t
      exact iff_of_false (fun ht => by
        obtain ⟨y,hy,_⟩ := v.back k ht
        exact empty _ hy) (h t)
    rwa [e]
  · let j : Below E a := ⟨l,hl⟩
    have lt : E j.val k.val := (next l).mpr (.inr rfl)
    have prev := Classical.byContradiction (fun h => mn _ lt hl ((iff' j).mpr h))
    obtain ⟨z,hz,h⟩ := hw.1.2 _ prev
    have e : (v.e k).val = z := by
      apply ext
      intro t
      rw [h]
      constructor
      · intro ht
        obtain ⟨y,hy,rfl⟩ := v.back k ht
        exact ((next _).mp hy).imp (v.rel y j).mp
          (fun e => congrArg Subtype.val (congrArg v.e (Subtype.ext e)))
      · rintro (ht|rfl)
        · obtain ⟨y,hy,rfl⟩ := v.back j ht
          exact (v.rel y k).mp ((next _).mpr (.inl hy))
        · exact (v.rel _ _).mp lt
    rwa [e]

theorem subset (Z : modelsZF E) (zs : SetTheory.models S.r Core.ZFC) (r : U) :
    ∃ d, setIncl S.r d v.b ∧ ∀ x, S.r (v.e x).val d ↔ E x.val r := by
  classical
  let f := fun x : Below E a => if E x.val r then (v.e x).val else v.b
  obtain ⟨g,hg,h⟩ := v.idx
  let F := fun x y => (E x r ∧ graphValue E g x y) ∨ (¬ E x r ∧ y = p.code v.b)
  have df : Def₂ E F := by
    intro α i j
    exact orD ((memC E i r).and (graphC E g i j))
      ((memC E i r).neg.and (Local.eqC (S := (⟨U,inferInstance,E⟩ : Stage)) E j _))
  have hf (x : Below E a) (y) : F x.val y ↔ p.code (f x) = y := by
    by_cases hx : E x.val r
    · simp only [F,hx,true_and,not_true_eq_false,false_and,or_false,f,ite_true]
      exact ⟨fun hy => (hg.1.2 _ x.property).unique (h x) hy,fun he => he ▸ h x⟩
    · simp [F,hx,f,eq_comm]
  obtain ⟨G,hG,V⟩ := Codes.restriction Z df a (fun i hi =>
    ⟨_,(hf ⟨i,hi⟩ _).mpr rfl,fun y hy => ((hf ⟨i,hi⟩ _).mp hy).symm⟩)
  obtain ⟨u,hu,vu⟩ := v.lists f ⟨G,hG,fun x => (V _ _).mpr ⟨x.property,(hf x _).mpr rfl⟩⟩
  obtain ⟨d,hd⟩ := separateD S (basicOfLocal (localOfZFC zs v.b)) v.b
    (R := fun x => graphValue S.r u x x) (graphC _ _ () ())
  refine ⟨d,fun x hx => ((hd x).mp hx).1,fun x => ?_⟩
  rw [hd,and_iff_right (v.e x).property]
  constructor
  · intro hi
    have e := (hu.1.2 _ (v.e x).property).unique hi (vu x)
    by_contra hn
    have ht := (v.e x).property
    simp [f,hn] at e
    rw [e] at ht
    exact noSelf (E := S.r) (fun φ h => zs φ (.inr h)) v.b ht
  · intro hi
    simpa [f,hi] using vu x
end View

def Rel (p : Chart E S) (x y : U) := ∃ a b, p.code a = x ∧ p.code b = y ∧ S.r a b

theorem Rel.iff (p : Chart E S) (x y) : Rel p (p.code x) (p.code y) ↔ S.r x y := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rwa [p.inj ha,p.inj hb] at h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem Rel.definable (p : Chart E S) : Def₂ E (Rel p) := p.mem

theorem View.distinguish {p : Chart E S} {a o : U} (v : View p a) (w : View p o)
    (Z : SetTheory.models E Core.ZFC) (zs : SetTheory.models S.r Core.ZFC)
    (f : U) (hf : graphOn E f a)
    (sub : ∀ x y, graphValue E f x y → setIncl E y o)
    (inj : ∀ x y z, graphValue E f x z → graphValue E f y z → x = y) :
    ∃ g, graphOn S.r g v.b ∧ ∀ i j, S.r i v.b → S.r j v.b →
      (∀ l, S.r l w.b →
        ((∃ x, graphValue S.r g i x ∧ S.r l x) ↔ ∃ y, graphValue S.r g j y ∧ S.r l y)) → i = j := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨h,gh,vh⟩ := w.idx
  let R := fun i y => (∃ x, p.code x = y) ∧ ∃ r, graphValue E f i r ∧
    ∀ j, E j o → ∀ z, graphValue E h j z → (Rel p z y ↔ E j r)
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    apply D.and
    · exact p.domain.sub (fun _ => .inl y)
    repeat' first | apply Rel.definable | apply iffD | apply graphC | apply D.mem | apply memC | apply D.and | apply D.ex | apply D.all | apply D.imp
  obtain ⟨u,gu,vu⟩ := selectGraph Z a R dr (by
    intro i hi
    obtain ⟨r,hr⟩ := (hf.1.2 i hi).exists
    obtain ⟨d,_,hd⟩ := w.subset H zs r
    refine ⟨_,⟨d,rfl⟩,_,hr,fun j hj z hz => ?_⟩
    rw [(gh.1.2 _ hj).unique hz (vh ⟨j,hj⟩),Rel.iff]
    exact hd ⟨j,hj⟩)
  have existsVal (i : Below E a) :
      ∃ d r, graphValue E u i.val (p.code d) ∧ graphValue E f i.val r ∧
        ∀ j, S.r (w.e j).val d ↔ E j.val r := by
    obtain ⟨_,hu,⟨x,rfl⟩,r,hr,q⟩ := vu _ i.property
    exact ⟨x,r,hu,hr,fun j => (Rel.iff p _ _).symm.trans (q _ j.property _ (vh j))⟩
  choose d r hu hr hd using existsVal
  obtain ⟨g,gg,vg⟩ := v.lists d ⟨u,gu,hu⟩
  refine ⟨g,gg,?_⟩
  have distinguish (i j : Below E a)
      (same : ∀ l, S.r l w.b → ((∃ x, graphValue S.r g (v.e i).val x ∧ S.r l x) ↔
        ∃ y, graphValue S.r g (v.e j).val y ∧ S.r l y)) : i = j := by
    have val (k : Below E a) (l : Below E o) :
        (∃ x, graphValue S.r g (v.e k).val x ∧ S.r (w.e l).val x) ↔ E l.val (r k) := by
      rw [← hd]
      exact ⟨fun ⟨x,hx,h⟩ => (gg.1.2 _ (v.e k).property).unique hx (vg k) ▸ h,
        fun h => ⟨_,vg k,h⟩⟩
    have e : r i = r j := by
      apply (extensionalitySemantics _).mp (H _ ((memZF _).mpr (by simp)))
      intro l
      by_cases hl : E l o
      · let k : Below E o := ⟨l,hl⟩
        exact (val i k).symm.trans ((same _ (w.e k).property).trans (val j k))
      · exact iff_of_false (fun h => hl (sub _ _ (hr i) l h)) (fun h => hl (sub _ _ (hr j) l h))
    exact Subtype.ext (inj _ _ _ (hr i) (e.symm ▸ hr j))
  intro x y hx hy same
  obtain ⟨i,hi⟩ := v.e.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := v.e.surjective ⟨y,hy⟩
  have e := distinguish i j (by rw [hi,hj]; exact same)
  exact congrArg Subtype.val (hi.symm.trans ((congrArg v.e e).trans hj))

open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem View.critical {p : Chart E S} {a : U} (v : View p a)
    (Z : SetTheory.models E Core.ZFC) (zs : SetTheory.models S.r Core.ZFC)
    (cl : Closed p) (l : Length E a) {κ : S.X} (meas : Measure.Expected.measurable S.r κ) :
    S.r v.b κ := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have h : modelsZF S.r := fun φ h => zs φ (.inr h)
  obtain ⟨ord,o,b,k,ho,pow,hk,le⟩ := l
  obtain ⟨⟨init,w₀,hw₀,lt⟩,u,mu⟩ := meas
  have ik : isInitial S.r κ := (sizeRealize S.r (fun _ => κ) () ()).2.2.1.mp init
  have hw : Omega.leastInductive S.r w₀ := (realOmegaSet (E := S.r) () (fun _ => w₀)).mp hw₀
  have len := omegaLength Z ho
  obtain ⟨w⟩ := view cl o len
  have sub := w.omegaBound H h ho hw
  have sm : S.r w.b κ := by
    rcases (ordinalComparison S.r h w.b κ (w.ord h len.1) ik.1).1 with t|e|t
    · exact t
    · exact (noSelf h w₀ (sub _ (by rw [e];exact lt))).elim
    · exact (noSelf h w₀ (sub _ (w.tr _ t _ lt))).elim
  have into : setIncl E a k := by
    rcases le with rfl|l
    · exact fun _ => id
    · exact hk.1.1 _ l
  obtain ⟨f,hf,rng,inj⟩ := injectionTrans H (inclusionInjection H into)
    (sizeInjections H hk.2.1).2
  obtain ⟨g,_,dist⟩ := v.distinguish w Z zs f hf
    (fun x y hx => (pow y).mp (rng x y hx)) inj
  obtain ⟨d,hd,hom⟩ := homogeneous h (zs _ (.inl rfl)) ik mu sm g g
    (fun j x => ∃ z, graphValue S.r g x z ∧ S.r j z)
    (fun r _ j x => Core.exist (Core.eval (some r) (some x) none ⊓ Core.mem (some j) none))
    (by
      intro β s r t j x he _
      let _ := Core.interpret S.r
      simp only [existClause,FirstOrder.Language.Formula.realize_inf,realEval,OrdCode.memR,
        Option.elim,he])
  obtain ⟨x,y,hx,hy,ne⟩ := twoPoints mu hd
  have below := mu.1.1.1.1.1 d hd
  rcases (ordinalComparison S.r h v.b κ (v.ord h ord) ik.1).1 with t|e|t
  · exact t
  · exact (ne (dist x y (by rw [e];exact below x hx) (by rw [e];exact below y hy)
      (fun l hl => hom l hl x y hx hy))).elim
  · exact (ne (dist x y (v.tr _ t _ (below x hx)) (v.tr _ t _ (below y hy))
      (fun l hl => hom l hl x y hx hy))).elim

theorem View.unique {p : Chart E S} {a : U} (v : View p a)
    (Z : modelsZF E) (ext : Ext S) (f : Below E a → S.X)
    (hf : Listed E a (fun i => p.code (f i)))
    (mem : ∀ i y, S.r y (f i) ↔ ∃ j, E j.val i.val ∧ y = f j) :
    ∀ i, (v.e i).val = f i := by
  obtain ⟨g,hg,vg⟩ := v.idx
  obtain ⟨h,hh,vh⟩ := hf
  let R := fun i => ¬ ∃ z, graphValue E g i z ∧ graphValue E h i z
  have d : D E (fun s : Unit → U => R (s ())) := by
    unfold R
    repeat' first | apply graphC | apply D.and | apply D.ex | apply D.neg
  have bad (i : Below E a) : R i.val ↔ (v.e i).val ≠ f i := by
    apply not_congr
    constructor
    · rintro ⟨z,hz,ht⟩
      exact p.inj (((hg.1.2 _ i.property).unique (vg i) hz).trans
        ((hh.1.2 _ i.property).unique ht (vh i)))
    · intro he
      exact ⟨_,vg i,by dsimp only; rw [he]; exact vh i⟩
  intro x
  by_contra fail
  obtain ⟨i,hi,no,mn⟩ := minimal Z a R d ⟨_,x.property,(bad _).mpr fail⟩
  let k : Below E a := ⟨i,hi⟩
  have prev (j : Below E a) (lt : E j.val i) : (v.e j).val = f j :=
    Classical.byContradiction (fun h => mn _ lt j.property ((bad j).mpr h))
  apply (bad k).mp no
  apply ext
  intro y
  rw [mem]
  constructor
  · intro h
    obtain ⟨j,lt,rfl⟩ := v.back k h
    exact ⟨_,lt,prev _ lt⟩
  · rintro ⟨j,lt,rfl⟩
    rw [← prev j lt]
    exact (v.rel _ _).mp lt

section
variable (A : Active S P T)

def Coord (s : Chart E S) (p : Chart E P) (x y : U) :=
  ∃ b : A.B.K, s.code b.val = x ∧ p.code (ground (B := A.B) b) = y

def Named (s : Chart E S) (p : Chart E P) (t : Chart E T) (x y : U) :=
  ∃ f : Fn A.B, ∃ b : A.B.Lg,
    kuratowski E (p.code f.val) (s.code b.val) x ∧
    t.code (A.repr (name A.F A.rank (f,b))) = y

theorem smallGround (i : A.B.K) (y : P.X) :
    P.r y (ground (B := A.B) i) ↔
      ∃ j : A.B.K, S.r j.val i.val ∧ y = ground (B := A.B) j := by
  rw [← A.parent,← A.supply]
  constructor
  · intro h
    have sub := SeedOrdinal.transitive A.B.ground.ord _ (A.B.identify i).property y h
    obtain ⟨j,hj⟩ := A.B.identify.surjective ⟨y,sub⟩
    exact ⟨j,(A.B.sameOrder _ _).mp (by rw [hj]; exact h), (congrArg Subtype.val hj).symm⟩
  · rintro ⟨j,h,rfl⟩
    exact (A.B.sameOrder _ _).mpr h

variable {s : Chart E S} {p : Chart E P} {t : Chart E T} {a : U}
  (v : View s a) (w : View p a) (lt : S.r v.b A.B.κ)

def smallIndex (i : Below E a) : A.B.K :=
  ⟨(v.e i).val,by rw [A.supply]; exact (SeedOrdinal.transitive
    (show IsOrdinal S.r A.B.κ by rw [← A.supply];exact A.B.small.ord)) _ lt _ (v.e i).property⟩

theorem align (Z : modelsZF E) (ext : Ext P) (coord : Def₂ E (Coord A s p)) :
    ∀ i, (w.e i).val = ground (B := A.B) (smallIndex A v lt i) := by
  apply w.unique Z ext
  · apply v.idx.map Z (R := Coord A s p) coord
    intro i y
    constructor
    · rintro ⟨j,hj,rfl⟩
      have e : j = smallIndex A v lt i := Subtype.ext (s.inj hj)
      rw [e]
    · exact fun h => ⟨smallIndex A v lt i,rfl,h⟩
  · intro i y
    rw [smallGround]
    constructor
    · rintro ⟨j,h,rfl⟩
      obtain ⟨k,lk,hk⟩ := v.back i h
      have e : smallIndex A v lt k = j := Subtype.ext hk
      exact ⟨k,lk,by rw [e]⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨_,(v.rel _ _).mp h,rfl⟩
end
section
variable (A : Active S P T) {s : Chart E S} {p : Chart E P} {t : Chart E T} {a : U}

theorem representatives (Z : SetTheory.models E Core.ZFC)
    (names : Def₂ E (Named A s p t))
    (xs : Below E a → T.X) (h : Listed E a (fun i => t.code (xs i))) :
    ∃ (f : Below E a → Fn A.B) (b : Below E a → A.B.Lg),
      Listed E a (fun i => p.code (f i).val) ∧ Listed E a (fun i => s.code (b i).val) ∧
      ∀ i, A.repr (name A.F A.rank (f i,b i)) = xs i := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨g,hg,vg⟩ := h
  let R := fun i z => ∃ y, graphValue E g i y ∧ Named A s p t z y
  have dr : Def₂ E R := by
    intro α i z
    unfold R
    apply D.ex
    apply D.and
    · apply graphC
    · apply names
  obtain ⟨u,gu,vu⟩ := selectGraph Z a R dr (by
    intro i hi
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,e⟩ := A.repr.surjective (xs ⟨i,hi⟩)
    obtain ⟨z,hz⟩ := (pairExists _ H (p.code f.val) (s.code b.val)).exists
    exact ⟨z,_,vg ⟨i,hi⟩,f,b,hz,congrArg t.code e⟩)
  have vals (i : Below E a) : ∃ (z : U) (f : Fn A.B) (b : A.B.Lg), graphValue E u i.val z ∧
      kuratowski E (p.code f.val) (s.code b.val) z ∧ A.repr (name A.F A.rank (f,b)) = xs i := by
    obtain ⟨z,hz,y,hy,f,b,pair,e⟩ := vu _ i.property
    exact ⟨z,f,b,hz,pair,t.inj (e.trans ((hg.1.2 _ i.property).unique hy (vg i)))⟩
  choose z f b hv pair val using vals
  have l : Listed E a z := ⟨u,gu,hv⟩
  refine ⟨f,b,l.map H (R := fun z x => ∃ y, kuratowski E x y z) ?_ ?_,
    l.map H (R := fun z y => ∃ x, kuratowski E x y z) ?_ ?_,val⟩
  · intro α x y; apply D.ex; apply pairD
  · exact fun i y => ⟨fun ⟨_,h⟩ => (pairUnique (pair i) h).1,fun e => e ▸ ⟨_,pair i⟩⟩
  · intro α x y; apply D.ex; apply pairD
  · exact fun i y => ⟨fun ⟨_,h⟩ => (pairUnique (pair i) h).2,fun e => e ▸ ⟨_,pair i⟩⟩

def seed (I : Fn A.B) (b : A.B.Lg) := A.repr (name A.F A.rank (I,b))

theorem seedListed (Z : modelsZF E) (names : Def₂ E (Named A s p t))
    (I : Fn A.B) (b : Below E a → A.B.Lg) (h : Listed E a (fun i => s.code (b i).val)) :
    Listed E a (fun i => t.code (seed A I (b i))) := by
  let R := fun x y => ∃ z u, u = p.code I.val ∧ kuratowski E u x z ∧ Named A s p t z y
  apply h.map Z (R := R)
  · intro α x y
    unfold R
    repeat' first | apply names | apply pairD | apply Local.eqC (S := (⟨U,inferInstance,E⟩ : Stage)) | apply D.ex | apply D.and
  intro i y
  constructor
  · rintro ⟨z,_,rfl,hz,f,d,hd,rfl⟩
    obtain ⟨e,k⟩ := pairUnique hz hd
    have ef : I = f := Subtype.ext (p.inj e)
    have ed : b i = d := Subtype.ext (s.inj k)
    rw [ef,ed]
    rfl
  · intro e
    obtain ⟨z,hz⟩ := (pairExists _ Z (p.code I.val) (s.code (b i).val)).exists
    exact ⟨z,_,rfl,hz,I,b i,hz,e⟩

theorem seedFacts (I : Fn A.B) (hi : ∀ i, value I i = ground i) :
    Function.Injective (seed A I) ∧
    (∀ b y, T.r y (seed A I b) ↔ ∃ a : A.B.Lg, S.r a.val b.val ∧ y = seed A I a) ∧
    (∀ i : A.B.K, A.map (ground (B := A.B) i) = seed A I (A.B.lift i)) ∧
    ∀ (f : Fn A.B) b y, graphValue T.r (A.map f.val) (seed A I b) y ↔
      y = A.repr (name A.F A.rank (f,b)) := by
  let j := fun x => name A.F A.rank (A.const x,⟨A.B.κ,A.B.lt⟩)
  have hj (x a) : j x = name A.F A.rank (A.const x,a) := by
    apply (same A.fragment _ _ _ _).mpr
    apply (eqIff A.fragment _ _ _).mpr
    exact (bigTrue A.F).mono fun w _ => (A.constant x _).trans (A.constant x _).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    have e := A.repr.injective h
    rw [same A.fragment,eqIff A.fragment] at e
    apply (SeedOrdinal.transferTest A.F A.F.laws.equality ![x,y]).mp
    exact e.mono fun w hw => by
      change value I (w x) = value I (w y) at hw
      rw [hi,hi] at hw
      exact A.B.identify.injective (Subtype.ext hw)
  · intro b y
    obtain ⟨x,rfl⟩ := A.repr.surjective y
    have m := A.iso (Core.mem (0 : Fin 2) 1) ![x,name A.F A.rank (I,b)]
    refine m.symm.trans ((SeedOrdinal.predecessors A.fragment A.F A.rank I hi b x).trans ?_)
    simp only [SeedOrdinal.lower,A.supply,seed,A.repr.injective.eq_iff]
  · intro i
    exact congrArg A.repr (SeedOrdinal.fixedSeed A.fragment A.F A.rank I hi A.const j A.constant hj i)
  · intro f b y
    obtain ⟨x,rfl⟩ := A.repr.surjective y
    let _ : Nonempty (Ult A.F A.rank) := ⟨x⟩
    have m := A.iso (Core.eval (0 : Fin 3) 1 2) ![j f.val,name A.F A.rank (I,b),x]
    simp only [Core.truth,evalReal] at m
    exact m.symm.trans ((SeedOrdinal.evalSeed A.fragment A.F A.rank I hi A.const j A.constant hj f b x).trans
      A.repr.injective.eq_iff.symm)
end
open private supplierColumn columns seedTest from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
section
variable (A : Active S P T) (I : Fn A.B) (hi : ∀ i, value I i = ground i)
include hi

theorem projection (m : Fin 2) :
    ∃ g, ∀ x : Fin 2 → A.B.Lg, ∀ y,
      graphValue T.r g (seed A I (A.B.large.pair (x 0) (x 1))) y ↔ y = seed A I (x m) := by
  obtain ⟨f,hf⟩ := OrdCode.proj A.fragment m
  refine ⟨A.map f.val,fun x y => ?_⟩
  rw [(seedFacts A I hi).2.2.2]
  apply iff_of_eq
  apply congrArg (y = ·)
  apply congrArg A.repr
  rw [same A.fragment,eqIff A.fragment]
  let b := A.B.large.pair (x 0) (x 1)
  let v : Fin 3 → A.B.Lg := ![x 0,x 1,b]
  have h : codeGraph A.B.large.pair 1 v := rfl
  apply ((SeedOrdinal.transferTest A.F (A.F.laws.coding 1) v).mpr h).mono
  intro w hw
  change A.B.small.pair (w (x 0)) (w (x 1)) = w b at hw
  change value f (w b) = value I (w (x m))
  rw [← hw,hi]
  exact hf (w ∘ x)

theorem transferRelation (nice : A.Nice) (zs : SetTheory.models S.r Core.ZFC)
    (a : A.B.Lg) (g : S.X) :
    ∃ R : T.X → T.X → Prop, Def₂ T.r R ∧ ∀ u v, R u v ↔
      ∃ i j : A.B.Lg, S.r i.val a.val ∧ S.r j.val a.val ∧ graphValue S.r g i.val j.val ∧
        u = seed A I i ∧ v = seed A I j := by
  have sameR (x y) : A.B.r x y ↔ S.r x y := by rw [A.supply]
  obtain ⟨x,sub,col⟩ := codedRelation A (localOfZFC zs _) a (graphValue S.r g)
    (by rw [A.supply];exact fun i j => graphC _ _ i j)
  let bound := A.B.large.pair a a
  by_cases ex : ∃ i, S.r i x
  · have pres : Present A.E.toShort x := by
      by_contra miss
      exact nice.2.2 _ ((sameR _ _).mp bound.property)
        ⟨x,fun z h => (sameR _ _).mpr (sub z ((sameR _ _).mp h)),miss⟩
    obtain ⟨i,hx⟩ := ex
    have sm : A.B.r i A.B.support :=
      SeedOrdinal.transitive A.B.large.ord _ bound.property i ((sameR _ _).mpr (sub i hx))
    obtain ⟨X,b,hb⟩ := supplierColumn A x pres ⟨⟨i,sm⟩,(sameR _ _).mpr hx⟩
    obtain ⟨f,hf⟩ := columns A.fragment X
    let y := A.repr (name A.F A.rank (f,b))
    have test (i : A.B.Lg) : T.r (seed A I i) y ↔ S.r i.val x := by
      have m := A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (I,i),name A.F A.rank (f,b)]
      exact m.symm.trans ((member A.fragment _ _ _ _).trans
        ((seedTest A.F I f hi X hf i b).trans ((hb i).symm.trans (sameR _ _))))
    obtain ⟨l,hl⟩ := projection A I hi 0
    obtain ⟨r,hr⟩ := projection A I hi 1
    let R := fun u v => ∃ z, T.r z (seed A I bound) ∧ T.r z y ∧
      graphValue T.r l z u ∧ graphValue T.r r z v
    refine ⟨R,?_,fun u v => ?_⟩
    · intro α i j
      unfold R
      repeat' first | apply memC | apply graphC | apply D.and | apply D.ex
    constructor
    · rintro ⟨z,hz,hy,h1,h2⟩
      obtain ⟨d,_,rfl⟩ := ((seedFacts A I hi).2.1 bound z).mp hz
      obtain ⟨j,k,rfl⟩ := A.B.large.onto d
      obtain ⟨hj,hk,h⟩ := (col j k).mp ((test _).mp hy)
      exact ⟨j,k,hj,hk,h,(hl ![j,k] u).mp h1,(hr ![j,k] v).mp h2⟩
    · rintro ⟨j,k,hj,hk,h,rfl,rfl⟩
      have m := (col j k).mpr ⟨hj,hk,h⟩
      exact ⟨_,((seedFacts A I hi).2.1 bound _).mpr ⟨_,sub _ m,rfl⟩,
        (test _).mpr m,(hl ![j,k] _).mpr rfl,(hr ![j,k] _).mpr rfl⟩
  · refine ⟨fun u v => ¬ u = u,fun i j => (eqD T.r i i).neg,fun u v => ?_⟩
    exact iff_of_false (fun h => h rfl)
      (fun ⟨i,j,l,r,h,_⟩ => ex ⟨_,(col i j).mpr ⟨l,r,h⟩⟩)
end
section
variable (A : Active S P T) {s : Chart E S} {a : U}
    (v : View s a) (lt : S.r v.b A.B.κ)
    (I : Fn A.B) (hi : ∀ i, value I i = ground i)

def indexSeed (i : Below E a) := seed A I (A.B.lift (smallIndex A v lt i))

def domainSeed := seed A I (A.B.lift ⟨v.b,by rw [A.supply];exact lt⟩)

include hi in
theorem seedDomain :
    ∀ y, T.r y (domainSeed A v lt I) ↔ ∃ i, indexSeed A v lt I i = y := by
  intro y
  unfold domainSeed
  rw [(seedFacts A I hi).2.1]
  constructor
  · rintro ⟨d,h,rfl⟩
    obtain ⟨i,e⟩ := v.e.surjective ⟨d.val,h⟩
    exact ⟨i,congrArg (seed A I) (Subtype.ext (congrArg (fun x : Below S.r v.b => x.val) e))⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(v.e i).property,rfl⟩

include hi in
theorem indexInj : Function.Injective (indexSeed A v lt I) := by
  intro i j e
  exact v.e.injective (Subtype.ext (congrArg (fun x : A.B.Lg => x.val) ((seedFacts A I hi).1 e)))

include hi in
theorem seedOrder (i j) : E i.val j.val ↔ T.r (indexSeed A v lt I i) (indexSeed A v lt I j) := by
  rw [v.rel]
  unfold indexSeed
  rw [(seedFacts A I hi).2.1]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨d,h,e⟩
    rw [← (seedFacts A I hi).1 e] at h
    exact h

include hi in
theorem seedTransitive : Core.transSet T.r (domainSeed A v lt I) := by
  intro y hy z hz
  obtain ⟨i,rfl⟩ := (seedDomain A v lt I hi _).mp hy
  obtain ⟨d,h,rfl⟩ := ((seedFacts A I hi).2.1 _ z).mp hz
  exact ((seedFacts A I hi).2.1 _ _).mpr ⟨_,v.tr _ (v.e i).property _ h,rfl⟩

include hi in
theorem seedGraph (nice : A.Nice) (zs : SetTheory.models S.r Core.ZFC)
    (zt : SetTheory.models T.r Core.ZFC)
    (b : Below E a → A.B.Lg) (lb : Listed E a (fun i => s.code (b i).val)) :
    ∃ h, graphOn T.r h (domainSeed A v lt I) ∧
      ∀ i, graphValue T.r h (indexSeed A v lt I i) (seed A I (b i)) := by
  obtain ⟨g,hg,vg⟩ := v.lists (fun i => (b i).val) lb
  have sub (x y) (hx : S.r x v.b) (hy : graphValue S.r g x y) :
      ∃ i, (v.e i).val = x ∧ (b i).val = y := by
    obtain ⟨i,h⟩ := v.e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val h,(hg.1.2 _ (v.e i).property).unique (vg i) (by rw [h];exact hy)⟩
  have inS (d : A.B.Lg) : S.r d.val A.B.support := by
    exact (show ∀ x, A.B.r x A.B.support → S.r x A.B.support by rw [A.supply];simp) _ d.property
  have below : S.r v.b A.B.support := inS (A.B.lift ⟨v.b,by rw [A.supply];exact lt⟩)
  obtain ⟨c,hc,bound⟩ := nice.1.2.2.1 v.b below g hg (by
    intro x y hx hy
    obtain ⟨i,_,rfl⟩ := sub x y hx hy
    exact inS _)
  have ord := (ordinalRealize S.r (fun _ => A.B.support) ()).2.1.mp nice.1.1
  have upper : ∃ d : A.B.Lg, setIncl S.r v.b d.val ∧ setIncl S.r c d.val := by
    let k : A.B.Lg := ⟨c,by rw [A.supply]; exact hc⟩
    let m : A.B.Lg := A.B.lift ⟨v.b,by rw [A.supply];exact lt⟩
    rcases ord.2.2.2.1 _ below _ hc with e|l|l
    · exact ⟨k,by change setIncl S.r v.b c;rw [e];exact fun _ => id,fun _ => id⟩
    · exact ⟨k,fun x hx => ord.2.2.2.2 _ (ord.1 _ below _ hx) _ below _ hc ⟨hx,l⟩,fun _ => id⟩
    · exact ⟨m,fun _ => id,v.tr _ l⟩
  obtain ⟨d,left,right⟩ := upper
  obtain ⟨R,dr,rule⟩ := transferRelation A I hi nice zs d g
  have matchR (i) (y) : R (indexSeed A v lt I i) y ↔ y = seed A I (b i) := by
    rw [rule]
    constructor
    · rintro ⟨j,k,_,_,h,e,rfl⟩
      have ej := (seedFacts A I hi).1 e
      rw [← ej] at h
      exact congrArg (seed A I) (Subtype.ext ((hg.1.2 _ (v.e i).property).unique h (vg i)))
    · rintro rfl
      exact ⟨A.B.lift (smallIndex A v lt i),b i,left _ (v.e i).property,
        right _ (bound _ _ (v.e i).property (vg i)),vg i,rfl,rfl⟩
  obtain ⟨h,gh,vh⟩ := selectGraph zt (domainSeed A v lt I) R dr (by
    intro x hx
    obtain ⟨i,rfl⟩ := (seedDomain A v lt I hi _).mp hx
    exact ⟨_,(matchR i _).mpr rfl⟩)
  refine ⟨h,gh,fun i => ?_⟩
  obtain ⟨y,hy,ry⟩ := vh _ ((seedDomain A v lt I hi _).mpr ⟨i,rfl⟩)
  rwa [← (matchR i _).mp ry]
end
section
variable (A : Active S P T) {s : Chart E S} {p : Chart E P} {t : Chart E T}

theorem activeClosure (Z : SetTheory.models E Core.ZFC)
    (zs : SetTheory.models S.r Core.ZFC) (zp : SetTheory.models P.r Core.ZFC)
    (cs : Closed s) (cp : Closed p) (nice : A.Nice)
    (names : Def₂ E (Named A s p t)) (coord : Def₂ E (Coord A s p)) : Closed t := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have zt := modelsStep (Iteration.Step.use (n := 0) le_rfl A) zp
  have ext : Ext P := (extensionalitySemantics _).mp (zp _ (.inr (.inl (.inl (by simp)))))
  have meas : Measure.Expected.measurable S.r A.B.κ := by
    have z : SetTheory.models (supplier A.B).r Core.ZFC := by
      change SetTheory.models A.B.r Core.ZFC
      rw [A.supply];exact zs
    have m := (D01_09a1.onUniverse.{u,u} (B := supplier A.B)
      ⟨rfl,rfl,fun _ => rfl⟩ z A.E).2
    change Measure.Expected.measurable A.B.r A.B.κ at m
    rwa [A.supply] at m
  obtain ⟨I,hi⟩ := SeedOrdinal.identityFn A.fragment
  intro a len
  obtain ⟨v⟩ := view cs a len
  obtain ⟨w⟩ := view cp a len
  have lt := v.critical Z zs cs len meas
  have fix (i) : A.map (w.e i).val = indexSeed A v lt I i := by
    rw [align A v w lt H ext coord i]
    exact (seedFacts A I hi).2.2.1 _
  let d := domainSeed A v lt I
  let idx := indexSeed A v lt I
  let e : Below E a → Below T.r d := fun i =>
    ⟨idx i,(seedDomain A v lt I hi _).mpr ⟨i,rfl⟩⟩
  have bij : Function.Bijective e := by
    refine ⟨fun _ _ h => indexInj A v lt I hi (congrArg Subtype.val h),fun y => ?_⟩
    obtain ⟨i,h⟩ := (seedDomain A v lt I hi _).mp y.property
    exact ⟨i,Subtype.ext h⟩
  refine ⟨d,seedTransitive A v lt I hi,Equiv.ofBijective e bij,seedOrder A v lt I hi,
    seedListed A H names I (fun i => A.B.lift (smallIndex A v lt i)) v.idx,?_⟩
  intro g hg xs hxs
  obtain ⟨f,b,lf,lb,hval⟩ := representatives A Z names xs ⟨g,hg,hxs⟩
  obtain ⟨F,hF,vF⟩ := w.lists (fun i => (f i).val) lf
  obtain ⟨B,hB,vB⟩ := seedGraph A v lt I hi nice zs zt b lb
  have moved (i) : graphValue T.r (A.map F) (idx i) (A.map (f i).val) := by
    let args := ![F,(w.e i).val,(f i).val]
    change graphValue T.r _ (indexSeed _ _ _ _ _) _
    rw [← fix]
    exact (graphFormulas T.r (A.map ∘ args) 0 1 2).2.1.mp
      ((activeElementary A (Core.eval 0 1 2) args).mp
        ((graphFormulas P.r args 0 1 2).2.1.mpr (vF i)))
  have fn : graphOn T.r (A.map F) (A.map w.b) := by
    let args := ![F,w.b]
    exact (graphFormulas T.r (A.map ∘ args) 0 1 1).2.2.1.mp
      ((activeElementary A (Core.functionGraph 0 1) args).mp
        ((graphFormulas P.r args 0 1 1).2.2.1.mpr hF))
  let R := fun x y => ∃ l m, graphValue T.r (A.map F) x l ∧ graphValue T.r B x m ∧
    graphValue T.r l m y
  have dr : Def₂ T.r R := by
    intro α x y
    unfold R
    repeat' first | apply graphC | apply graphD | apply D.ex | apply D.and
  have eval (i) (y) : R (idx i) y ↔ y = xs i := by
    rw [← hval i,← (seedFacts A I hi).2.2.2]
    constructor
    · rintro ⟨l,m,hl,hm,h⟩
      rw [(fn.1.2 _ ((fn.1.1 _).mpr ⟨_,hl⟩)).unique hl (moved i),
        (hB.1.2 _ ((hB.1.1 _).mpr ⟨_,hm⟩)).unique hm (vB i)] at h
      exact h
    · exact fun h => ⟨_,_,moved i,vB i,h⟩
  obtain ⟨r,gr,vr⟩ := selectGraph zt d R dr (by
    intro x hx
    obtain ⟨i,rfl⟩ := (seedDomain A v lt I hi _).mp hx
    exact ⟨_,(eval i _).mpr rfl⟩)
  refine ⟨r,gr,fun i => ?_⟩
  obtain ⟨y,hy,h⟩ := vr _ (e i).property
  rw [(eval i y).mp h] at hy
  exact hy
end

theorem rootModels (Z : SetTheory.models E Core.ZFC) (p : Chart E S)
    (onto : Function.Surjective p.code)
    (rel : ∀ x y, S.r x y ↔ E (p.code x) (p.code y)) :
    SetTheory.models S.r Core.ZFC := by
  let _ := Core.interpret S.r
  let _ := Core.interpret E
  let e : FirstOrder.Language.Equiv L S.X U :=
    { toEquiv := Equiv.ofBijective p.code ⟨p.inj,onto⟩
      map_fun' := fun f => nomatch f
      map_rel' := fun r x => (rel _ _).symm }
  intro φ h
  exact (FirstOrder.Language.StrongHomClass.realize_sentence e φ).mpr (Z φ h)

def StageResult (p : Chart E S) :=
  SetTheory.models S.r Core.ZFC ∧ Founded p ∧ Closed p

theorem nextStage (Z : SetTheory.models E Core.ZFC) {n k : ℕ}
    (edge : Iteration.Step n k S P T) (s : Chart E S) (p : Chart E P) (t : Chart E T)
    (hs : StageResult s) (hp : k ≤ n → StageResult p)
    (pad : edge.data = none → Def₂ E (fun x y => ∃ a, p.code a = x ∧ t.code (edge.map a) = y))
    (useEdge : ∀ A, edge.data = some A → A.Nice ∧ Def₂ E (Named A s p t) ∧ Def₂ E (Coord A s p)) :
    StageResult t := by
  cases edge with
  | pad M =>
    have h := hp le_rfl
    exact ⟨h.1,changeChart (fun φ h => Z φ (.inr h)) p t (pad rfl) h.2⟩
  | use le A =>
    have h := hp le
    obtain ⟨nice,names,coord⟩ := useEdge A rfl
    have zt := modelsStep (Iteration.Step.use le A) h.1
    have cl := activeClosure A Z hs.1 h.1 hs.2.2 h.2.2 nice names coord
    exact ⟨zt,foundedOfClosed Z t zt cl,cl⟩

theorem stages : stagesExpected.{u} := by
  intro U _ E Z D t p pres nice _ n dom
  suffices StageResult (p n) from this.2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      exact ⟨rootModels Z _ pres.root pres.relation,
        root (fun φ h => Z φ (.inr h)) _ pres.root pres.relation⟩
    | succ n =>
      have prev (i) (h : i ≤ n) := ih i (Nat.lt_succ_of_le h)
        (fun j hj => dom j (hj.trans (Nat.lt_succ_of_le h)))
      have hn := dom n n.lt_succ_self
      refine nextStage Z (t.step n hn) _ _ _ (prev n le_rfl) (prev _) (pres.pads n hn) ?_
      intro A he
      have act : t.At n A := ⟨hn,he⟩
      exact ⟨nice.1 n A act,pres.names n A act,pres.coordinates n A act⟩


section
variable {W : Type m} [Nonempty W] {X : Type v} {r : X → X → Prop}
  {t : W → W → Prop} {c : X → W}

private theorem belowLevels (Z : modelsZF t) (L : Collapses r r t c c)
    (inj : Function.Injective c) (dom : D t (fun v : Unit → W => ∃ x, c x = v ()))
    {R : W → W → Prop} (ranks : Rank.ranks t R) (dr : Def₂ t R)
    {top V : X} (lev : Levels r top V) (tr : Core.transSet r top) :
    ∀ x α, R (c x) α → t α (c top) → r x V := by
  obtain ⟨f,hf,lv⟩ := lev
  have dm := diagram L inj
  have h := dm.graph (show c f = c f from rfl) (show c top = c top from rfl) hf
  have ev (a A) (v : graphValue r f a A) : graphValue t (c f) (c a) (c A) := by
    obtain ⟨_,_,rfl,rfl,hv⟩ := dm.val (show c f = c f from rfl) v
    exact hv
  have domD {β : Type} (i : β) : D t (fun v => ∃ x, c x = v i) :=
    dom.sub (fun _ => .inl i)
  let Bad := fun α => ∃ z y, (∃ x, c x = z) ∧ R z α ∧ graphValue t (c f) α y ∧
    ¬ setIncl t z y
  have d : D t (fun v : Unit → W => Bad (v ())) := by
    unfold Bad setIncl
    repeat' first | apply domD | apply dr | apply graphC | apply D.mem | apply D.all | apply D.neg | apply D.imp | apply D.and | apply D.ex
  have convert (x A : X) : setIncl t (c x) (c A) ↔ Sub r x A := by
    constructor
    · intro sub y hy
      exact (dm.mem rfl rfl).mpr (sub _ ((dm.mem rfl rfl).mp hy))
    · intro sub z hz
      obtain ⟨y,hy,rfl⟩ := (L.quotient _ _).mp hz
      exact (dm.mem rfl rfl).mp (sub _ hy)
  have good : ¬ ∃ α, t α (c top) ∧ Bad α := by
    intro ex
    obtain ⟨α,hα,⟨_,y,⟨x,rfl⟩,rx,vy,no⟩,mn⟩ := minimal Z (c top) Bad d ex
    obtain ⟨a,ha,rfl⟩ := (L.quotient _ _).mp hα
    obtain ⟨A,vA⟩ := (hf.1.2 _ ha).exists
    rw [(h.1.2 _ hα).unique vy (ev _ _ vA)] at no
    apply no
    apply (convert _ _).mpr
    intro u hu
    obtain ⟨β,hβ⟩ := (ranks.1 (c u)).exists
    have lt : t β (c a) := ((ranks.2 _ _ rx).2.1 β).mpr
      ⟨_,(dm.mem rfl rfl).mp hu,_,hβ,.inr rfl⟩
    obtain ⟨b,hb,rfl⟩ := (L.quotient _ _).mp lt
    have bt := tr _ ha _ hb
    obtain ⟨B,vB⟩ := (hf.1.2 _ bt).exists
    apply (lv b bt B vB u ?_).2 a ha hb A vA
    apply (convert _ _).mp
    by_contra fail
    exact mn _ lt ((dm.mem rfl rfl).mp bt) ⟨_,_,⟨u,rfl⟩,hβ,ev _ _ vB,fail⟩
  intro x α rx lt
  obtain ⟨a,ha,rfl⟩ := (L.quotient _ _).mp lt
  obtain ⟨A,vA⟩ := (hf.1.2 _ ha).exists
  apply (lv a ha A vA x ?_).1
  apply (convert _ _).mp
  by_contra fail
  exact good ⟨_,lt,_,_,⟨x,rfl⟩,rx,ev _ _ vA,fail⟩
end

theorem rankBridge : rankBridgeExpected.{u,v,w,m} := by
  intro M Q U _ B F E ρ d t i c Z L inj dom levels
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ : Nonempty (Ult F ρ) := ⟨d.j B.cut⟩
  have el : SetTheory.elementary B.s (edge F ρ) d.j := by
    obtain ⟨a,j,ha,hj,h,_⟩ := (laws d.groundFragment F ρ).embedding
    have e : d.j = j := by
      funext x
      let z : B.Lg := ⟨B.κ,B.lt⟩
      rw [d.image x z,hj x z,same d.groundFragment,eqIff d.groundFragment]
      exact (bigTrue F).mono fun _ _ => (d.constant x _).trans (ha x _).symm
    rw [e]
    exact @h
  have lvl : Levels B.s B.cut (d.V 1) := by
    obtain ⟨f,hf,lv⟩ := levels
    refine ⟨f,hf,fun a ha y hy x hx => ?_⟩
    have h := lv a ha y hy x hx
    exact ⟨d.left.mono 0 x h.1,h.2⟩
  obtain ⟨_,seed⟩ := SeedOrdinal.seeds d.groundFragment F ρ d.c d.j d.constant d.image
  have tr := SeedOrdinal.transitive seed.height.1
  have C : Collapses (edge F ρ) (edge F ρ) t c c := ⟨L.ext,L.quotient,L.quotient⟩
  obtain ⟨R,_,hh,dr⟩ := Codes.hierarchyExists (r := t) Z
  refine ⟨R,hh.1,dr,fun b le x α rx lt => ?_⟩
  apply belowLevels Z C inj dom hh.1 dr ((moveLevels el _ _).mp lvl) tr x α rx
  rcases le with rfl|h
  · exact lt
  obtain ⟨y,hy,rfl⟩ := (L.quotient _ _).mp lt
  exact (L.quotient _ _).mpr ⟨_,tr _ h _ hy,rfl⟩

section
variable {U : Type u} [Nonempty U] {E : U → U → Prop}
  {M : U → Stage.{u}} (p : ∀ i, Chart E (M i))

private theorem lengthD (Z : SetTheory.models E Core.ZFC) {α : Type} (x : α) :
    D E (fun s => Length E (s x)) := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨b,hb⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) o
  obtain ⟨k,⟨hk,_⟩,_⟩ := cardinalExists E H (Z _ (.inl rfl)) b
  have ext := (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
  let V : Stage := ⟨U,inferInstance,E⟩
  have le := ((Local.eqC (S := V) E x k).neg.and (memC E x k).neg).neg
  refine ((D.ord E x).and le).cong ?_
  intro s
  simp only [not_and_or,not_not]
  constructor
  · exact fun h => ⟨h.1,o,b,k,ho,hb,hk,h.2⟩
  rintro ⟨ord,w,c,l,hw,hc,hl,h⟩
  have ew : w = o := ext _ _ fun t => ⟨hw.2 _ ho.1 t,ho.2 _ hw.1 t⟩
  subst w
  have ec : c = b := ext _ _ fun t => (hc t).trans (hb t).symm
  subst c
  have el := (cardinalComparison E H b b l k hl hk).2.mp
    ((cardinalComparison E H b b k k hk hk).2.mpr rfl)
  exact ⟨ord,el ▸ h⟩

private def IndexGraph (i a b f : U) :=
  InStage p i b ∧
  (∀ x y, MemberAt p i x b → MemberAt p i y x → MemberAt p i y b) ∧
  graphOn E f a ∧
  (∀ x y, graphValue E f x y → MemberAt p i y b) ∧
  (∀ y, MemberAt p i y b → ∃ x, graphValue E f x y) ∧
  (∀ x z y, graphValue E f x y → graphValue E f z y → x = z) ∧
  ∀ x y z w, graphValue E f x y → graphValue E f z w → (E x z ↔ MemberAt p i y w)

private def ListsAt (i a b f : U) :=
  ∀ g, graphOn E g a → (∀ x y, graphValue E g x y → InStage p i y) →
    ∃ h, FunctionAt p i h b ∧
      ∀ x y z, graphValue E f x y → graphValue E g x z → ValueAt p i h y z

private def CompleteAt (i : U) :=
  ∀ a, Length E a → ∃ b f, IndexGraph p i a b f ∧ ListsAt p i a b f

set_option maxHeartbeats 1000000 in
private theorem completeD (Z : SetTheory.models E Core.ZFC) (d : Uniform p) :
    D E (fun s : Unit → U => CompleteAt p (s ())) := by
  let V : Stage := ⟨U,inferInstance,E⟩
  unfold CompleteAt IndexGraph ListsAt
  repeat' first | apply lengthD Z | apply d.dom | apply d.mem | apply d.fn | apply d.val
                | apply Local.graphOnD V | apply graphD | apply D.mem | apply eqD | apply iffD
                | apply D.and | apply D.ex | apply D.all | apply D.imp

private theorem member_iff (i : U) (a b : (M i).X) :
    MemberAt p i ((p i).code a) ((p i).code b) ↔ (M i).r a b :=
  Rel.iff (p i) a b

private theorem value_iff (i : U) (a b c : (M i).X) :
    ValueAt p i ((p i).code a) ((p i).code b) ((p i).code c) ↔
      graphValue (M i).r a b c := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    rwa [(p i).inj hx,(p i).inj hy,(p i).inj hz] at h
  · exact fun h => ⟨a,b,c,rfl,rfl,rfl,h⟩

private theorem complete_of_closed (i : U) (cl : Closed (p i)) : CompleteAt p i := by
  intro a ha
  obtain ⟨b,tr,e,order,⟨f,hf,vf⟩,lists⟩ := cl a ha
  have read (x y) (h : graphValue E f x y) :
      ∃ j : Below E a, j.val = x ∧ (p i).code (e j).val = y := by
    have hx := (hf.1.1 x).mpr ⟨_,h⟩
    exact ⟨⟨x,hx⟩,rfl,(hf.1.2 x hx).unique (vf ⟨x,hx⟩) h⟩
  refine ⟨(p i).code b,f,⟨⟨_,rfl⟩,?_,hf,?_,?_,?_,?_⟩,?_⟩
  · rintro _ _ ⟨x,z,rfl,hz,h⟩ ⟨y,w,rfl,hw,g⟩
    rw [(p i).inj hz] at h
    rw [(p i).inj hw] at g
    exact (member_iff p i _ _).mpr (tr _ h _ g)
  · intro x y h
    obtain ⟨j,_,rfl⟩ := read _ _ h
    exact (member_iff p i _ _).mpr (e j).property
  · rintro _ ⟨x,z,rfl,hz,h⟩
    rw [(p i).inj hz] at h
    obtain ⟨j,hj⟩ := e.surjective ⟨x,h⟩
    exact ⟨_,by simpa only [hj] using vf j⟩
  · intro x z y h g
    obtain ⟨j,rfl,rfl⟩ := read _ _ h
    obtain ⟨k,rfl,hk⟩ := read _ _ g
    exact congrArg Subtype.val (e.injective (Subtype.ext ((p i).inj hk.symm)))
  · intro x y z w h g
    obtain ⟨j,rfl,rfl⟩ := read _ _ h
    obtain ⟨k,rfl,rfl⟩ := read _ _ g
    exact (order j k).trans (member_iff p i _ _).symm
  intro g hg cov
  have ex (j : Below E a) : ∃ y, graphValue E g j.val ((p i).code y) := by
    obtain ⟨v,hv⟩ := (hg.1.2 _ j.property).exists
    obtain ⟨y,rfl⟩ := cov _ _ hv
    exact ⟨_,hv⟩
  choose ys hy using ex
  obtain ⟨h,gh,vh⟩ := lists g hg ys hy
  refine ⟨_,⟨h,b,rfl,rfl,gh⟩,?_⟩
  intro x y z h₁ h₂
  obtain ⟨j,rfl,rfl⟩ := read _ _ h₁
  rw [(hg.1.2 _ j.property).unique h₂ (hy j)]
  exact (value_iff p i _ _ _).mpr (vh j)

private theorem closed_of_complete (i : U) (cl : CompleteAt p i) : Closed (p i) := by
  intro a ha
  obtain ⟨_,f,⟨⟨b,rfl⟩,tr,hf,ran,onto,inj,order⟩,lists⟩ := cl a ha
  have ex (j : Below E a) : ∃ y : Below (M i).r b,
      graphValue E f j.val ((p i).code y.val) := by
    obtain ⟨v,hv⟩ := (hf.1.2 _ j.property).exists
    obtain ⟨y,z,rfl,hz,h⟩ := ran _ _ hv
    rw [(p i).inj hz] at h
    exact ⟨⟨y,h⟩,hv⟩
  choose e he using ex
  have bij : Function.Bijective e := by
    constructor
    · intro j k h
      apply Subtype.ext
      exact inj _ _ _ (he j) (by rw [h]; exact he k)
    intro y
    obtain ⟨x,hx⟩ := onto _ ((member_iff p i _ _).mpr y.property)
    have h := (hf.1.1 x).mpr ⟨_,hx⟩
    exact ⟨⟨x,h⟩,Subtype.ext ((p i).inj ((hf.1.2 x h).unique (he ⟨x,h⟩) hx))⟩
  refine ⟨b,?_,Equiv.ofBijective e bij,?_,⟨f,hf,he⟩,?_⟩
  · intro x hx y hy
    exact (member_iff p i _ _).mp (tr _ _ ((member_iff p i _ _).mpr hx)
      ((member_iff p i _ _).mpr hy))
  · exact fun j k => (order _ _ _ _ (he j) (he k)).trans (member_iff p i _ _)
  intro g hg ys hy
  have cov (x y) (h : graphValue E g x y) : InStage p i y := by
    have hx := (hg.1.1 x).mpr ⟨_,h⟩
    exact ⟨_,(hg.1.2 x hx).unique (hy ⟨x,hx⟩) h⟩
  obtain ⟨_,⟨h,z,rfl,hz,gh⟩,vh⟩ := lists g hg cov
  rw [(p i).inj hz] at gh
  exact ⟨h,gh,fun j => (value_iff p i _ _ _).mp (vh _ _ _ (he j) (hy j))⟩


private def slot {α : Type} (t : L.Term α) : α :=
  match t with
  | .var i => i
  | .func f _ => nomatch f

private theorem slot_real {α : Type} {X : Type u} [L.Structure X] (t : L.Term α) (v : α → X) :
    t.realize v = v (slot t) := by
  cases t with
  | var => rfl
  | func f => exact nomatch f

variable (dom : Def₂ E (InStage p))
  (mem : ∀ {α : Type} (i x y : α), D E (fun s => MemberAt p (s i) (s x) (s y)))

include dom mem in
private theorem uniformFormula {α : Type} {n : ℕ} (φ : L.BoundedFormula α n)
    {β : Type} (i : β) (f : α → β) (g : Fin n → β) :
    ∃ R, D E R ∧ ∀ (s : β → U) (x : α → (M (s i)).X) (b : Fin n → (M (s i)).X),
      (∀ j, (p (s i)).code (x j) = s (f j)) →
      (∀ j, (p (s i)).code (b j) = s (g j)) →
      (R s ↔ ExtenderTruth.holds (M (s i)).r φ x b) := by
  have coord {β : Type} {n} (i : β) (f : α → β) (g : Fin n → β)
      (s : β → U) (x : α → (M (s i)).X) (b : Fin n → (M (s i)).X)
      (hx : ∀ j, (p (s i)).code (x j) = s (f j))
      (hb : ∀ j, (p (s i)).code (b j) = s (g j)) (j : α ⊕ Fin n) :
      (p (s i)).code (Sum.elim x b j) = s (Sum.elim f g j) := by
    cases j with
    | inl a => exact hx a
    | inr a => exact hb a
  induction φ generalizing β with
  | falsum =>
    refine ⟨_,(eqD E i i).neg,?_⟩
    exact fun _ _ _ _ _ => iff_of_false (fun h => h rfl) id
  | equal t r =>
    refine ⟨_,eqD E (Sum.elim f g (slot t)) (Sum.elim f g (slot r)),?_⟩
    intro s x b hx hb
    simp only [ExtenderTruth.holds,FirstOrder.Language.BoundedFormula.Realize,slot_real,
      ← coord i f g s x b hx hb, (p (s i)).inj.eq_iff]
  | rel r ts =>
    let a := Fin.cast r.down.symm 0
    let c := Fin.cast r.down.symm 1
    refine ⟨_,mem i (Sum.elim f g (slot (ts a))) (Sum.elim f g (slot (ts c))),?_⟩
    intro s x b hx hb
    let _ := Core.interpret (M (s i)).r
    change _ ↔ (M (s i)).r ((ts a).realize (Sum.elim x b)) ((ts c).realize (Sum.elim x b))
    rw [slot_real,slot_real,← coord i f g s x b hx hb,← coord i f g s x b hx hb]
    exact member_iff p _ _ _
  | imp _ _ ih ik =>
    obtain ⟨_,d,h⟩ := ih i f g
    obtain ⟨_,e,k⟩ := ik i f g
    exact ⟨_,d.imp e,fun s x b hx hb => imp_congr (h s x b hx hb) (k s x b hx hb)⟩
  | @all m φ ih =>
    obtain ⟨R,d,h⟩ := ih (some i) (some ∘ f) (Fin.snoc (some ∘ g) none)
    let Q := fun (s : β → U) (y : U) => InStage p (s i) y → R (fun j => j.elim y s)
    have dq : D E (fun s : Option β → U => Q (s ∘ some) (s none)) := by
      apply D.imp (dom (some i) none)
      exact d.cong fun s => by
        have e : (fun j : Option β => j.elim (s none) (s ∘ some)) = s := by
          funext j; cases j <;> rfl
        rw [e]
    refine ⟨_,D.all (R := Q) dq,?_⟩
    intro s x b hx hb
    have atY (y : (M (s i)).X) :=
      h (fun j => j.elim ((p (s i)).code y) s) x (Fin.snoc b y) hx (by
        intro j
        cases j using Fin.lastCases with
        | last => simp
        | cast j => simpa using hb j)
    constructor
    · exact fun H y => (atY y).mp (H _ ⟨y,rfl⟩)
    · rintro H _ ⟨y,rfl⟩
      exact (atY y).mpr (H y)
include dom mem in

/-- The two uniform atomic relations suffice. All required formula instances
are obtained by syntactic induction, including over nonstandard models. -/
theorem Uniform.ofRelations : Uniform p := by
  refine ⟨dom,mem,?_,?_,?_⟩
  · intro α i x y
    obtain ⟨R,d,h⟩ := uniformFormula p dom mem (Core.functionGraph (0 : Fin 2) 1)
      i ![x,y] Fin.elim0
    refine ((dom i x).and ((dom i y).and d)).cong ?_
    intro s
    have e (a b : (M (s i)).X) (ha : (p (s i)).code a = s x) (hb : (p (s i)).code b = s y) :
        R s ↔ graphOn (M (s i)).r a b :=
      (h s ![a,b] default (by intro j; fin_cases j <;> assumption) (fun j => j.elim0)).trans
        (graphFormulas _ ![a,b] 0 1 0).2.2.1
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,hr⟩
      exact ⟨a,b,ha,hb,(e a b ha hb).mp hr⟩
    · rintro ⟨a,b,ha,hb,hr⟩
      exact ⟨⟨a,ha⟩,⟨b,hb⟩,(e a b ha hb).mpr hr⟩
  · intro α i x y z
    obtain ⟨R,d,h⟩ := uniformFormula p dom mem (Core.eval (0 : Fin 3) 1 2)
      i ![x,y,z] Fin.elim0
    refine ((dom i x).and ((dom i y).and ((dom i z).and d))).cong ?_
    intro s
    have e (a b c : (M (s i)).X) (ha : (p (s i)).code a = s x)
        (hb : (p (s i)).code b = s y) (hc : (p (s i)).code c = s z) :
        R s ↔ graphValue (M (s i)).r a b c :=
      (h s ![a,b,c] default (by intro j; fin_cases j <;> assumption) (fun j => j.elim0)).trans
        (graphFormulas _ ![a,b,c] 0 1 2).2.1
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,hr⟩
      exact ⟨a,b,c,ha,hb,hc,(e a b c ha hb hc).mp hr⟩
    · rintro ⟨a,b,c,ha,hb,hc,hr⟩
      exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,(e a b c ha hb hc).mpr hr⟩
  · intro φ
    obtain ⟨R,d,h⟩ := uniformFormula p dom mem φ () Empty.elim Fin.elim0
    exact d.cong fun s => h s default default (fun j => nomatch j) (fun j => j.elim0)

private theorem inductionOnNodes (H : modelsZF E) (nodes : U) (tr : transSet E nodes)
    (P : U → Prop) (d : D E (fun s : Unit → U => P (s ())))
    (step : ∀ i, E i nodes → (∀ j, E j i → P j) → P i) :
    ∀ i, E i nodes → P i := by
  intro i hi
  by_contra bad
  obtain ⟨j,hj,fail,mn⟩ := minimal H nodes (fun j => ¬ P j) d.neg ⟨i,hi,bad⟩
  exact fail (step j hj fun k hk => Classical.byContradiction (mn k hk (tr j hj k hk)))

private theorem Transition.move {S P T : Stage.{u}} {s : Chart E S} {q : Chart E P}
    {t : Chart E T} (h : Transition s q t) (φ : L.Sentence)
    (hp : Core.satisfies P.r φ default) : Core.satisfies T.r φ default := by
  have h₁ : SetTheory.models P.r ({φ} : L.Theory) := by
    intro ψ hψ
    obtain rfl : ψ = φ := hψ
    exact hp
  cases h with
  | pad => exact hp
  | active =>
    rename_i A nice names coord
    exact modelsStep (Iteration.Step.use (n := 0) le_rfl A) h₁ φ rfl

private theorem Transition.propagate (Z : SetTheory.models E Core.ZFC)
    {S P T : Stage.{u}} {s : Chart E S} {q : Chart E P}
    {t : Chart E T} (h : Transition s q t) (hs : StageResult s) (hp : StageResult q) :
    StageResult t := by
  cases h with
  | pad =>
    rename_i d
    exact ⟨hp.1,changeChart (fun φ h => Z φ (.inr h)) _ _ d hp.2⟩
  | active =>
    rename_i A nice names coord
    refine nextStage Z (Iteration.Step.use (n := 0) le_rfl A) _ _ _ hs (fun _ => hp)
      (by simp [Iteration.Step.data]) ?_
    intro B hB
    cases Option.some.inj hB
    exact ⟨nice,by assumption,by assumption⟩

/-- Internal induction first for each sentence separately, then for the
single first-order condition expressing closure under ambient graphs. -/
theorem indexed : indexedExpected.{u} := by
  intro U _ E Z o nodes _ _ tr M p d steps
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have models (i) (hi : E i nodes) : SetTheory.models (M i).r Core.ZFC := by
    intro φ hφ
    refine inductionOnNodes H nodes tr (fun j => Core.satisfies (M j).r φ default)
      (d.sentence φ) ?_ i hi
    intro j hj prev
    rcases steps j hj with ⟨_,onto,rel⟩ | ⟨a,b,_,hb,edge⟩
    · exact rootModels Z _ onto rel φ hφ
    · exact edge.move φ (prev b hb)
  have good (i) (hi : E i nodes) (cl : CompleteAt p i) : StageResult (p i) := by
    have c := closed_of_complete p i cl
    exact ⟨models i hi,foundedOfClosed Z _ (models i hi) c,c⟩
  intro i hi
  apply good i hi
  refine inductionOnNodes H nodes tr (CompleteAt p) (completeD p Z d) ?_ i hi
  intro j hj prev
  apply complete_of_closed
  rcases steps j hj with ⟨_,onto,rel⟩ | ⟨a,b,succ,hb,edge⟩
  · exact (root H _ onto rel).2
  · have earlier (k) (hk : E k j) := good k (tr j hj k hk) (prev k hk)
    exact (edge.propagate Z (earlier a ((succ a).mpr (.inr rfl))) (earlier b hb)).2.2

end
end Internal
end PC2D1.FND06.D01_09b1
