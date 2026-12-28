import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped unitInterval
open P202.Cellular P202.Topology P202.Topology.HomotopyExtension Topology
universe u v
namespace JointTopology.Homotopy.HWeakLift
open HCG HReplacements HPi HCylinder
open private points glue embedding from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder

private theorem generatedLift {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]
    (p : C(X,Y)) (hp : weakEquivalence p)
    (W : Type u) [TopologicalSpace W] [CWStructure W] (A : Subcomplex W)
    (h : C(W,Y)) (a : C(A,X)) (ha : ∀ z : A, p (a z) = h z.val) :
    ∃ g : C(W,X), (∀ z : A, g z.val = a z) ∧ h.HomotopicRel (p.comp g) A.carrier := by
  obtain ⟨⟨cg,hi,_⟩,_,hj,hr,hj',D,d0,d1,_⟩ := HCylinder.factor.{v,v} p
  let i : C(X,cylinder p) := ⟨_,hi⟩
  let j : C(Y,cylinder p) := ⟨_,hj⟩
  let r : C(cylinder p,Y) := ⟨_,hr⟩
  have wr : weakEquivalence r := weakHomotopyEquivalence_of_deformation r j hj'
    { toFun := fun z => D (forgetK.symm (z.2,z.1))
      continuous_toFun := D.continuous.comp ((HCGMaps.product (cylinder p) I).comp continuous_swap)
      map_zero_left := d0
      map_one_left := d1 }
  have wi := (HWeakLaws.twoOfThree i r).2.1 wr hp
  let S := Set.range (cylinderIn p)
  let e : X ≃ₜ S := (embedding p).toHomeomorph
  have ws : weakEquivalence (⟨Subtype.val,continuous_subtype_val⟩ : C(S,cylinder p)) := by
    have eq : i.comp (e.symm : C(S,X)) = (⟨Subtype.val,continuous_subtype_val⟩ : C(S,cylinder p)) := by
      ext z
      exact congrArg Subtype.val (e.apply_symm_apply z)
    rw [← eq]
    exact weakHomotopyEquivalence_comp _ _ (homeomorph_weakHomotopyEquivalence e.symm) wi
  obtain ⟨meet,van⟩ := (HRelWeak.vanishing S).mp ws
  let seg : (i.comp a).Homotopy ((j.comp h).comp (CWSpec.inclusion W A)) :=
    { toFun := fun z => cylinderPoint p (forgetK.symm (a z.2,z.1))
      continuous_toFun := (points p).comp ((a.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun _ => rfl
      map_one_left := fun z => (glue p (a z)).trans (congrArg j (ha z)) }
  obtain ⟨b,H,hH⟩ := cwHomotopyExtension W _ A (j.comp h) (i.comp a) seg.symm
  have hb (z : A) : b z.val = i (a z) :=
    (H.apply_one z.val).symm.trans ((hH 1 z).trans (seg.symm.apply_one z))
  have first : h.HomotopicRel (r.comp b) A.carrier := by
    refine ⟨{ toFun := fun z => r (H z)
              continuous_toFun := r.continuous.comp H.continuous
              map_zero_left := fun x => (congrArg r (H.apply_zero x)).trans (hj' (h x))
              map_one_left := fun x => congrArg r (H.apply_one x)
              prop' := ?_ }⟩
    intro t x hx
    exact (congrArg r (hH t ⟨x,hx⟩)).trans (ha ⟨x,hx⟩)
  obtain ⟨c,hc,Hc⟩ := C2_1.compression W A _ S b
    (fun x hx => ⟨a ⟨x,hx⟩,(hb ⟨x,hx⟩).symm⟩)
    (fun x => meet (b x)) (fun n _ _ z _ => van n z)
  let q : C(W,S) := ⟨fun x => ⟨c x,hc ⟨x,rfl⟩⟩, c.continuous.subtype_mk _⟩
  let g := (e.symm : C(S,X)).comp q
  have eg (x : W) : i (g x) = c x := congrArg Subtype.val (e.apply_symm_apply (q x))
  refine ⟨g,fun z => (embedding p).injective ?_,?_⟩
  · exact (eg z.val).trans ((Hc.fst_eq_snd z.property).symm.trans (hb z))
  · have he : p.comp g = r.comp c := by
      ext x
      exact congrArg r (eg x)
    rw [he]
    exact first.trans (Hc.comp_continuousMap r)

private theorem kcontinuous {W : Type u} [TopologicalSpace W] [CWStructure W]
    {Y : Type v} [TopologicalSpace Y] (h : C(W,Y)) :
    Continuous (forgetK.symm ∘ h) := by
  apply (continuityTest _).mpr
  intro n c
  exact HCGMaps.liftContinuous (h.continuous.comp (characteristic W n c).continuous)

theorem lift : HWeakLift.Spec.lift.{u,v} := by
  intro X Y _ _ p hp W _ _ A h a ha
  obtain ⟨cx,wx⟩ := HCGMaps.weak X
  obtain ⟨cy,wy⟩ := HCGMaps.weak Y
  let px : C(K X,X) := ⟨_,cx⟩
  let py : C(K Y,Y) := ⟨_,cy⟩
  let k : C(K X,K Y) := ⟨_,HCGMaps.liftContinuous (p.continuous.comp cx)⟩
  have wk := (HWeakLaws.twoOfThree k py).2.1 wy ((HWeakLaws.twoOfThree px p).1 wx hp)
  obtain ⟨cw,_⟩ := CWTopology.induced A
  obtain ⟨g,hg,H⟩ := generatedLift k wk W A ⟨_,kcontinuous h⟩ ⟨_,kcontinuous a⟩
    (fun z => congrArg forgetK.symm (ha z))
  exact ⟨px.comp g,fun z => congrArg px (hg z),H.comp_continuousMap py⟩

open P202.Topology.CellularApproximation.Cylinder

theorem reflectRel {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (hp : weakEquivalence p)
    {W : Type u} [TopologicalSpace W] [CWStructure W] (A : Subcomplex W)
    {f g : C(W,X)} (agree : Set.EqOn f g A.carrier)
    (H : (p.comp f).HomotopicRel (p.comp g) A.carrier) :
    f.HomotopicRel g A.carrier := by
  obtain ⟨D⟩ := H
  let := cylinderCWStructure W
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex W A
  have faces (z : B) : z.val.1 = 0 ∨ z.val.1 = 1 ∨ z.val.2 ∈ A.carrier :=
    show z.val ∈ cylinderRelativeSet A from hB ▸ z.property
  obtain ⟨t,ht,ht'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  let a : C(B,X) :=
    { toFun := fun z => if z.val.1 ≤ t then f z.val.2 else g z.val.2
      continuous_toFun := by
        apply Continuous.if_le (f.continuous.comp continuous_subtype_val.snd)
          (g.continuous.comp continuous_subtype_val.snd) continuous_subtype_val.fst continuous_const
        intro z he
        rcases faces z with h|h|h
        · exact (ht.ne (h.symm.trans he)).elim
        · exact (ht'.ne (he.symm.trans h)).elim
        · exact agree h }
  have a0 (z : B) (hz : z.val.1 = 0) : a z = f z.val.2 :=
    ite_eq_left (hz.trans_le ht.le)
  have a1 (z : B) (hz : z.val.1 = 1) : a z = g z.val.2 :=
    ite_eq_right (not_le.mpr (ht'.trans_eq hz.symm))
  have side (z : B) (hz : z.val.2 ∈ A.carrier) : a z = f z.val.2 := by
    change (if z.val.1 ≤ t then f z.val.2 else g z.val.2) = _
    rw [agree hz, ite_self]
  have lifts (z : B) : p (a z) = D.toHomotopy.toContinuousMap z.val := by
    change p (a z) = D (z.val.1,z.val.2)
    rcases faces z with h|h|h
    · rw [a0 z h,h,D.apply_zero]; rfl
    · rw [a1 z h,h,D.apply_one]; rfl
    · rw [side z h,D.eq_fst _ h]; rfl
  obtain ⟨G,hG,_⟩ := lift p hp _ B _ a lifts
  have mem {z : I × W} (hz : z ∈ cylinderRelativeSet A) : z ∈ B.carrier := by
    rwa [hB]
  exact ⟨{ toFun := G
           continuous_toFun := G.continuous
           map_zero_left := fun x =>
             (hG ⟨(0,x),mem (Or.inl rfl)⟩).trans (a0 _ rfl)
           map_one_left := fun x =>
             (hG ⟨(1,x),mem (Or.inr (Or.inl rfl))⟩).trans (a1 _ rfl)
           prop' := fun s x hx =>
             (hG ⟨(s,x),mem (Or.inr (Or.inr hx))⟩).trans (side _ hx) }⟩

private theorem classes {M N : Type u} (s : Setoid M) (t : Setoid N) (k : M → N)
    (iff : ∀ a b, t.r (k a) (k b) ↔ s.r a b)
    (surj : ∀ b, ∃ a, t.r (k a) b) :
    ∃ F : Quotient s → Quotient t, Function.Bijective F ∧
      ∀ a, F (Quotient.mk s a) = Quotient.mk t (k a) := by
  refine ⟨Quotient.map k (fun {a b} => (iff a b).mpr), ⟨?_,?_⟩, fun _ => rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound ((iff a b).mp (Quotient.exact h))
  · intro b
    induction b using Quotient.inductionOn with
    | _ b =>
      obtain ⟨a,ha⟩ := surj b
      exact ⟨Quotient.mk s a, Quotient.sound ha⟩

theorem free : HWeakLift.Spec.free.{u} := by
  intro X Y _ _ p hp W _ _
  let A : Subcomplex W := ⟨fun _ => ∅,fun _ _ h => False.elim h⟩
  have hem : A.carrier = ∅ := by
    ext x
    simp [Subcomplex.carrier,A]
  refine classes (HWeakLift.Spec.freeSetoid W X) (HWeakLift.Spec.freeSetoid W Y)
    (fun f => p.comp f) ?_ ?_
  · intro f g
    change (p.comp f).Homotopic (p.comp g) ↔ f.Homotopic g
    rw [← ContinuousMap.homotopicRel_empty, ← ContinuousMap.homotopicRel_empty
      (f₀ := f), ← hem]
    exact ⟨reflectRel p hp A (by simp [hem]), fun h => h.comp_continuousMap p⟩
  · intro h
    let _ : IsEmpty A := ⟨fun z => hem.le z.property⟩
    obtain ⟨g,_,H⟩ := lift p hp W A h ⟨isEmptyElim,continuous_of_const fun z => isEmptyElim z⟩
      (fun z => isEmptyElim z)
    exact ⟨g,H.symm.homotopic⟩

theorem pointed : HWeakLift.Spec.pointed.{u} := by
  intro X Y _ _ x y p hp W _ _ w hw
  obtain ⟨A,hA⟩ := hw
  refine classes (basedSetoid w x) (basedSetoid w y)
    (fun g => ⟨p.val.comp g.val, (congrArg p.val g.property).trans p.property⟩) ?_ ?_
  · intro f g
    change (p.val.comp f.val).HomotopicRel (p.val.comp g.val) {w} ↔
      f.val.HomotopicRel g.val {w}
    rw [← hA]
    refine ⟨reflectRel p.val hp A ?_, fun h => h.comp_continuousMap p.val⟩
    rw [hA]
    rintro _ rfl
    exact f.property.trans g.property.symm
  · intro h
    have hw' (z : A) : z.val = w := hA.le z.property
    obtain ⟨g,hg,H⟩ := lift p.val hp W A h.val (ContinuousMap.const A x)
      (fun z => p.property.trans (h.property.symm.trans (congrArg h.val (hw' z).symm)))
    rw [hA] at H
    exact ⟨⟨g,hg ⟨w,by rw [hA]; exact Set.mem_singleton _⟩⟩,H.symm⟩

end JointTopology.Homotopy.HWeakLift
