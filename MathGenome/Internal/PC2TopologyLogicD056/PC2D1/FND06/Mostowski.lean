import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Mostowski
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Mostowski
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Collapse
open JointFoundations.FND02.Core.Recursion
open private representOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03

theorem sets : Expected.sets.{u} := mostowski

theorem classes : Expected.classes.{u} := by
  intro k D R
  obtain ⟨B,q,h⟩ := classMostowski.{u} D R
  refine ⟨B,q,?_⟩
  intro M _ E H v sl wf ex
  have hz : modelsZF E := H
  obtain ⟨i,eqn,uniq⟩ := h E hz v sl wf ex
  refine ⟨i,eqn,uniq,?_,?_⟩
  · intro x hx
    obtain ⟨o,ho,_⟩ := (omegaExists E hz).exists
    obtain ⟨_,a,_,ha,hx',_⟩ := predecessorLayers E hz D R v sl o ho x hx
    exact ⟨a,ha,hx'⟩
  intro a ha
  refine ⟨representOn hz D R v a,?_⟩
  intro r hr
  have minimal : minimalProperty E a r := by
    intro b sub ne
    obtain ⟨x,hx,m⟩ := wf b (fun t ht => ha.1 t (sub t ht)) ne
    exact ⟨x,hx,fun y hy e => m y hy ((hr y (sub y hy) x (sub x hx)).mp e)⟩
  have rel (y) (hy : E y a) (x) (hx : E x a) :
      graphValue E r y x ↔ instanceRel E R v y x :=
    (hr y hy x hx).trans ⟨And.right,fun e => ⟨ha.1 y hy,e⟩⟩
  have ext : extensional (fun x => E x a) (graphValue E r) := by
    intro x hx y hy same
    apply ex x (ha.1 x hx) y (ha.1 y hy)
    intro t ht
    constructor
    · intro e
      have ta := ha.2 x hx t ⟨ht,e⟩
      exact (rel t ta y hy).mp ((same t ta).mp ((rel t ta x hx).mpr e))
    · intro e
      have ta := ha.2 y hy t ⟨ht,e⟩
      exact (rel t ta x hx).mp ((same t ta).mpr ((rel t ta y hy).mpr e))
  refine ⟨minimal,ext,?_⟩
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E hz q v a (fun t ht => i.2.2.1 t (ha.1 t ht))
  obtain ⟨b,hb,_⟩ := existsRange E hz f
  have localIso : setIso E a r b f := by
    refine ⟨hf,?_,fun x z e => ((val x z).mp e).1,?_,hb,?_,?_⟩
    · intro z hz' w hw
      obtain ⟨x,fx⟩ := (hb z).mp hz'
      obtain ⟨hx,qx⟩ := (val x z).mp fx
      obtain ⟨t,ht,e,qt⟩ := (eqn x z qx w).mp hw
      exact (hb w).mpr ⟨t,(val t w).mpr ⟨ha.2 x hx t ⟨ht,e⟩,qt⟩⟩
    · intro x hx
      exact hf.1.2 x hx
    · intro x y z fx fy
      exact i.2.2.2.2.1 x y z ((val x z).mp fx).2 ((val y z).mp fy).2
    · intro x y z w fx fy
      obtain ⟨hx,qx⟩ := (val x z).mp fx
      obtain ⟨hy,qy⟩ := (val y w).mp fy
      exact (rel x hx y hy).trans (i.2.2.2.2.2 x y z w qx qy)
  obtain ⟨_,_,_,_,un⟩ := mostowski E hz a r minimal ext
  obtain ⟨eb,ef⟩ := un b f localIso
  refine ⟨b,f,localIso,val,?_⟩
  intro d g ig
  obtain ⟨ed,eg⟩ := un d g ig
  exact ⟨ed.trans eb.symm,eg.trans ef.symm⟩

theorem restriction : Expected.restriction.{u} := by
  intro α β r s wf j hj c d hc hd x
  induction x using wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro b
    rw [hd,hc]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨y,hy,rfl⟩ := (hj x z).mp hz
      exact ⟨y,hy,(ih y hy).symm.trans e⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨j y,(hj x _).mpr ⟨y,hy,rfl⟩,(ih y hy).trans e⟩

theorem fixes : Expected.fixes.{u} := by
  intro H T sub tr c hc
  have aux (z : ZFSet.{u}) : ∀ h : z ∈ H, z ∈ T → c ⟨z,h⟩ = z := by
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro h ht
      apply ZFSet.ext
      intro b
      rw [hc]
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [ih y.val hy y.property (tr z ht y.val hy)]
        exact hy
      · intro hb
        have bt := tr z ht b hb
        exact ⟨⟨b,sub bt⟩,hb,ih b hb (sub bt) bt⟩
  exact fun x => aux x.val x.property

theorem externalCollapse : Expected.externalCollapse.{u} := by
  intro α r wf ext
  let step (x : α) (f : ∀ y, r y x → ZFSet.{u}) : ZFSet.{u} :=
    ZFSet.range (fun y : {y // r y x} => f y.val y.property)
  let c : α → ZFSet.{u} := wf.fix step
  have images : Images r c := by
    intro x b
    have unfoldC : c x = step x (fun y _ => c y) := WellFounded.fix_eq wf step x
    rw [unfoldC]
    unfold step
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨y,e⟩ => ⟨y.val,y.property,e⟩,fun ⟨y,h,e⟩ => ⟨⟨y,h⟩,e⟩⟩
  -- Induction on just one side rules out collisions with arbitrary nodes.
  have inj : Function.Injective c := by
    intro x y
    induction x using wf.induction generalizing y with
    | h x ih =>
      intro e
      apply ext
      intro t
      constructor
      · intro tx
        have ht := (images x (c t)).mpr ⟨t,tx,rfl⟩
        rw [e] at ht
        obtain ⟨u,uy,eq⟩ := (images y _).mp ht
        rwa [ih t tx eq.symm]
      · intro ty
        have ht := (images y (c t)).mpr ⟨t,ty,rfl⟩
        rw [← e] at ht
        obtain ⟨u,ux,eq⟩ := (images x _).mp ht
        rwa [← ih u ux eq]
  refine ⟨ZFSet.range c,c,⟨?_,fun _ => ZFSet.mem_range,inj,?_⟩,images,?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    intro b hb
    obtain ⟨y,_,e⟩ := (images x b).mp hb
    exact ZFSet.mem_range.mpr ⟨y,e⟩
  · intro x y
    rw [images]
    refine ⟨fun e => ⟨x,e,rfl⟩,?_⟩
    rintro ⟨t,ht,e⟩
    rwa [← inj e]
  intro C g isoG
  have hg : Images r g := by
    intro x b
    constructor
    · intro hb
      have hC := (isoG.2.1 (g x)).mpr ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (isoG.2.1 b).mp (isoG.1 _ hC hb)
      exact ⟨y,(isoG.2.2.2 y x).mpr hb,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (isoG.2.2.2 y x).mp hy
  have same : g = c := by
    apply funext
    apply restriction r r wf id _ c g images hg
    intro x b
    exact ⟨fun h => ⟨b,h,rfl⟩,fun ⟨y,h,e⟩ => (show y = b from e) ▸ h⟩
  subst g
  exact ⟨ZFSet.ext fun z => (isoG.2.1 z).trans ZFSet.mem_range.symm,rfl⟩

end PC2D1.FND06.Mostowski
