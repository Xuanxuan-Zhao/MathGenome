import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

namespace Trace
variable (T : Trace A S k q m)

theorem low_level : smoothLevel (A := A) (S := S) T.low :=
  ⟨T.N,fun x => T.cyl (x,0),T.compact,T.cylinder.comp (isEmbedding_graph continuous_const),
    rfl,T.bottom,Set.ext fun x => T.fixed (x,0)⟩

theorem high_subset : T.high ⊆ T.region := by
  rintro x (⟨p,_,rfl⟩|h)
  · exact Or.inl (mem_range_self p)
  obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp h
  exact Or.inr (mem_iUnion.mpr ⟨i,mem_range_self z⟩)

theorem ends_disjoint : Disjoint T.low T.high := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ (⟨p,⟨h,_⟩,e⟩|h)
  · exact one_ne_zero (h.symm.trans (congrArg Prod.snd (T.cylinder.injective e)))
  obtain ⟨i,z,_,e⟩ := mem_iUnion.mp h
  obtain ⟨w,hp,_⟩ := (T.glue i (x,0) z).mp e.symm
  exact zero_ne_one (Prod.mk.inj hp).2

/-- Local change of direction, with the same underlying geometric region. -/
def Turns : Prop := ∃ R : Trace A S q k m, R.low = T.high ∧ R.high = T.low ∧ R.region = T.region
end Trace

namespace Schedule
variable (D : Schedule A L U S c)

def before : Fin (d+2) → ProductRegion X := Fin.cases D.initial (fun i => D.after i.castSucc)

@[simp] theorem before_zero : D.before 0 = D.initial := rfl
@[simp] theorem before_succ (i : Fin (d+1)) : D.before i.succ = D.after i.castSucc :=
  by simp [before]

theorem before_top (i : Fin (d+2)) : (D.before i).top = (D.trace i).low := by
  cases i using Fin.cases with
  | zero => exact D.first.symm
  | succ i => rw [before_succ,D.next]

def future (j : ℕ) : Set X :=
  if h : j < d+2 then
    let i := (⟨j,h⟩ : Fin (d+2)).rev
    (D.past i.val ∪ (D.trace i).region)ᶜ ∪ (D.trace i).high
  else univ

theorem future_at (n : Fin (d+2)) :
    D.future n.val = (D.past n.rev.val ∪ (D.trace n.rev).region)ᶜ ∪ (D.trace n.rev).high := by
  unfold future; rw [dite_eq_left n.isLt]

theorem future_first : D.future 0 = range (D.after (Fin.last (d+1))).map := by
  let i := Fin.last (d+1)
  have eq := D.step i
  rw [D.full _ (by simp [i])] at eq
  rw [show 0 = (0 : Fin (d+2)).val from rfl,D.future_at,Fin.rev_zero,← D.join]
  change (D.past i.val ∪ (D.trace i).region)ᶜ ∪
    ((D.past i.val ∪ (D.trace i).region) ∩ range (D.after i).map) = _
  ext x
  have h := eq.subset (mem_univ x)
  change x ∈ D.past i.val ∪ (D.trace i).region ∪ range (D.after i).map at h
  simp only [mem_union,mem_compl_iff,mem_inter_iff] at *
  unfold i at *
  tauto

theorem future_meet (i : Fin (d+2)) :
    D.future i.val ∩ (D.trace i.rev).region = (D.trace i.rev).high := by
  rw [future_at,union_inter_distrib_right,
    inter_eq_self_of_subset_left (D.trace i.rev).high_subset,
    (disjoint_compl_left.mono_right subset_union_right).inter_eq,empty_union]

theorem future_trace (i : Fin (d+2)) :
    D.future i.val ∪ (D.trace i.rev).region = (D.past i.rev.val)ᶜ ∪ (D.trace i.rev).low := by
  rw [future_at,union_assoc,union_eq_self_of_subset_left (D.trace i.rev).high_subset,
    ← D.meet]
  ext x
  simp only [mem_union,mem_compl_iff,mem_inter_iff]
  grind

theorem future_join (i : Fin (d+2)) :
    (D.future i.val ∪ (D.trace i.rev).region) ∩ range (D.before i.rev).map =
      (D.trace i.rev).low := by
  rw [D.future_trace]
  have sub (j : Fin (d+2)) : range (D.before j).map ⊆ D.past j.val := by
    cases j using Fin.cases with
    | zero => rw [before_zero,Fin.val_zero,D.begin_eq]
    | succ j =>
      rw [before_succ,show j.succ.val = j.castSucc.val+1 from rfl,D.step j.castSucc]
      exact subset_union_right
  rw [union_inter_distrib_right,(disjoint_compl_left.mono_right (sub i.rev)).inter_eq,
    empty_union,← D.before_top,inter_eq_self_of_subset_left (D.before i.rev).top_subset]

theorem future_step (i : Fin (d+2)) :
    D.future (i.val+1) = D.future i.val ∪ (D.trace i.rev).region ∪ range (D.before i.rev).map := by
  rw [future_trace,union_assoc,union_eq_self_of_subset_left
    (show (D.trace i.rev).low ⊆ range (D.before i.rev).map by
      rw [← D.before_top]; exact ProductRegion.top_subset _)]
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.rev_last,before_zero,Fin.val_zero,D.begin_eq,compl_union_self]
    simp [future]
  | cast j =>
    rw [show j.castSucc.val+1 = j.succ.val from rfl,D.future_at j.succ,Fin.rev_succ,
      Fin.rev_castSucc,before_succ,show j.rev.succ.val = j.rev.castSucc.val+1 from rfl,D.step j.rev.castSucc,← D.join]
    ext x
    simp only [mem_union,mem_compl_iff,mem_inter_iff]
    grind

def rebuild (R : Levels A S (dual d c))
    (hR : ∀ i, (R i).low = (D.trace i.rev).high ∧
      (R i).high = (D.trace i.rev).low ∧ (R i).region = (D.trace i.rev).region) :
    Schedule A U L S (dual d c) := by
  refine {
    bound := fun n hn => by simp [dual,not_le.mpr hn]
    initial := (D.after (Fin.last (d+1))).reverse
    start := D.last
    trace := R
    after := fun i => (D.before i.rev).reverse
    face := fun i => (D.before_top i.rev).trans (hR i).2.1.symm
    cuts := fun i => by rw [(hR i).2.1]; exact (D.trace i.rev).low_level
    first := by rw [(hR 0).1,Fin.rev_zero,ProductRegion.reverse_top,D.face]
    next := ?_
    last := by rw [Fin.rev_last,before_zero,ProductRegion.reverse_top,D.start]
    regular := ?_
    past := D.future
    begin_eq := D.future_first.trans (ProductRegion.reverse_range _).symm
    meet := fun i => by rw [(hR i).1,(hR i).2.2,D.future_meet]
    join := fun i => by rw [(hR i).2.1,(hR i).2.2,ProductRegion.reverse_range,D.future_join]
    step := fun i => by rw [(hR i).2.2,ProductRegion.reverse_range,D.future_step]
    full := fun n hn => by simp [future,not_lt.mpr hn] }
  · intro i
    rw [(hR i.succ).1,Fin.rev_succ,Fin.rev_castSucc,before_succ,
      ProductRegion.reverse_top,D.face]
  · intro P hp
    have source : ∃ Z, P = Z.reverse ∧ (Z = D.initial ∨ Z ∈ range D.after) := by
      rcases hp with rfl|⟨i,rfl⟩
      · exact ⟨_,rfl,Or.inr (mem_range_self _)⟩
      refine ⟨D.before i.rev,rfl,?_⟩
      generalize i.rev = j
      cases j using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j.castSucc,(D.before_succ j).symm⟩
    obtain ⟨Z,rfl,hZ⟩ := source
    obtain ⟨reg,compact,vertical⟩ := D.regular Z hZ
    exact ⟨Z.reverse_regular reg,Z.top_compact compact,Z.reverse_side vertical⟩

theorem reverse_schedule (h : ∀ i, (D.trace i).Turns) :
    Nonempty (Schedule A U L S (dual d c)) := by
  have ex (i : Fin (d+2)) :
      ∃ R : Trace A S i.val (d+1-i.val) (dual d c i.val),
        R.low = (D.trace i.rev).high ∧ R.high = (D.trace i.rev).low ∧
        R.region = (D.trace i.rev).region := by
    have hq : i.rev.val = d+1-i.val := by simp [Fin.rev]
    have hk : d+1-i.rev.val = i.val := by omega
    have hm : dual d c i.val = c i.rev.val := by rw [hq,dual,ite_eq_left (by omega)]
    have aux (v w z : ℕ) (hv : v = d+1-i.rev.val) (hw : w = i.rev.val)
        (hz : z = c i.rev.val) :
        ∃ R : Trace A S v w z, R.low = (D.trace i.rev).high ∧
          R.high = (D.trace i.rev).low ∧ R.region = (D.trace i.rev).region := by
      subst v w z
      exact h i.rev
    exact aux _ _ _ hk.symm hq.symm hm
  choose R hR using ex
  exact ⟨D.rebuild R hR⟩
end Schedule

open SmoothManifolds.CornerData

theorem Sided.turn {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (h : ∀ i, (p.trace i).Turns) :
    ∃ r : Sided W U L S (dual d c),
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t) := by
  obtain ⟨D⟩ := p.toSchedule.reverse_schedule h
  let R : ProductRegion X := ⟨p.sideBase,p.sideMap,p.sideEmb,p.fixed⟩
  have reg : R.regular (cornerAtlas W) := p.smooth
  let r : Sided W U L S (dual d c) := {
    toSchedule := D
    sideBase := R.reverse.base
    sideMap := R.reverse.map
    sideEmb := R.reverse.emb
    base_eq := p.end_eq
    fixed := R.reverse.zero
    end_eq := R.reverse_top.trans p.base_eq
    side_eq := R.reverse_range.trans p.side_eq
    smooth := R.reverse_regular reg
    ends := p.ends.symm
    depth := fun a ha x hx => by simpa only [union_comm U L] using p.depth a ha x hx }
  exact ⟨r,fun x => ⟨R.up x,R.reverse_at x⟩⟩

end IndexGeometry.TOP08.HandleBlockGeometry
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
namespace Trace
variable {A : Atlas X (d+1)} {S : Set X} (T : Trace A S k q 0)
theorem vacant_high : T.high = range (fun x => T.cyl (x,1)) := by
  ext x
  simp [high]

theorem vacant_region : T.region = range T.cyl := by simp [region]

def vacantReverse : Trace A S q k 0 := by
  let b := fun z : T.N.X × I => T.cyl (z.1,unitInterval.symm z.2)
  have smooth (z) : matchesAt (pair (charts T.N.smooth) (ambient Subtype.val)) (tests A) b z := by
    intro n s f x _
    let u := Prod.snd ∘ f
    have hu : ambient Subtype.val s u x ↔ ambient Subtype.val s (unitInterval.symm ∘ u) x :=
      ⟨ProductRegion.symm_plot,fun v => by simpa [Function.comp_def] using ProductRegion.symm_plot v⟩
    exact (and_congr Iff.rfl hu).trans (T.product _ (by simp) n s
      (fun t => ((f t).1,unitInterval.symm (u t))) x rfl)
  exact {
    N := T.N
    compact := T.compact
    cyl := b
    cylinder := T.cylinder.comp ((Homeomorph.refl T.N.X).isEmbedding.prodMap unitInterval.symmHomeomorph.isEmbedding)
    foot := Fin.elim0
    framed := fun i => Fin.elim0 i
    apart := fun i => Fin.elim0 i
    interiorFeet := fun i => Fin.elim0 i
    disk := Fin.elim0
    disks := fun i => Fin.elim0 i
    separate := fun i => Fin.elim0 i
    glue := fun i => Fin.elim0 i
    fixed := fun z => T.fixed (z.1,unitInterval.symm z.2)
    away := fun i => Fin.elim0 i
    product := fun z _ => smooth z
    bottom := by
      intro y n s f x _
      have c : ambient Subtype.val s (fun _ => (0:I)) x :=
        ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩
      exact (and_iff_left c).symm.trans (smooth _ n s (fun t => (f t,0)) x rfl) }

theorem vacant_ends : T.vacantReverse.low = T.high ∧ T.vacantReverse.high = T.low ∧
    T.vacantReverse.region = T.region := by
  let R := T.vacantReverse
  change R.low = T.high ∧ R.high = T.low ∧ R.region = T.region
  refine ⟨?_,?_,?_⟩
  · rw [vacant_high]; simp [low,R,vacantReverse]
  · rw [vacant_high]; simp [low,R,vacantReverse]
  · rw [vacant_region,vacant_region]
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨(z.1,unitInterval.symm z.2),rfl⟩
    · rintro ⟨⟨y,t⟩,rfl⟩
      exact ⟨(y,unitInterval.symm t),by simp [R,vacantReverse]⟩

theorem vacant_turns : T.Turns := ⟨_,T.vacant_ends⟩
end Trace
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

/-- The incoming end of a single cap must be smoothly standard. -/
def StandardEnd (A : Atlas X (d+1)) (Y : Set X) : Prop :=
  ∃ j : Wall (d+1) 0 → X, IsEmbedding j ∧ range j = Y ∧
    ∀ z, matchesAt (wallPlots (d+1) 0) (tests A) j z

theorem StandardEnd.transfer {B : Type} [TopologicalSpace B] (P : Plots B)
    {f g : B → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (mf : ∀ z, matchesAt P (tests A) f z)
    (mg : ∀ z, matchesAt P (tests A) g z)
    (h : StandardEnd A (range f)) : StandardEnd A (range g) := by
  obtain ⟨j,ej,rj,mj⟩ := h
  choose u hu using fun w => rj.subset (mem_range_self (f := j) w)
  have e : f ∘ u = j := funext hu
  have eu : IsEmbedding u := hf.of_comp_iff.mp (e.symm ▸ ej : IsEmbedding (f ∘ u))
  have su : Function.Surjective u := by
    intro b
    obtain ⟨w,hw⟩ := rj.symm.subset (mem_range_self (f := f) b)
    exact ⟨w,hf.injective ((hu w).trans hw)⟩
  refine ⟨g ∘ u,hg.comp eu,by rw [range_comp,su.range_eq,image_univ],?_⟩
  intro z n s v x hx
  have a := mf _ n s (u ∘ v) x rfl
  rw [← Function.comp_assoc,e] at a
  exact ((mj _ n s v x hx).trans a.symm).trans (mg _ n s (u ∘ v) x rfl)

theorem StandardEnd.product {B : Type} [TopologicalSpace B] (P : Plots B)
    {f : B × I → X} (hf : IsEmbedding f)
    (mf : ∀ z, matchesAt (pair P (ambient Subtype.val)) (tests A) f z)
    (h : StandardEnd A (range fun x => f (x,1))) :
    StandardEnd A (range fun x => f (x,0)) := by
  have slice (t : I) (b : B) : matchesAt P (tests A) (fun x => f (x,t)) b := by
    intro n s v x _
    have ht : ambient Subtype.val s (fun _ => t) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact (and_iff_left ht).symm.trans (mf _ n s (fun y => (v y,t)) x rfl)
  exact transfer P (hf.comp (isEmbedding_graph continuous_const))
    (hf.comp (isEmbedding_graph continuous_const)) (slice 1) (slice 0) h

theorem StandardEnd.slab (R : ProductRegion X) (hr : R.regular A)
    (h : StandardEnd A R.top) : StandardEnd A R.base := by
  have b := product _ R.emb hr h
  rwa [show (fun x => R.map (x,0)) = Subtype.val from funext R.zero,Subtype.range_val] at b

theorem Trace.cap (T : Trace A S (d+1) 0 1) (h : T.high = ∅) :
    StandardEnd A T.low := by
  have sur : Function.Surjective (T.foot 0) := by
    intro b
    by_contra hn
    have hb : T.cyl (b,1) ∈ T.high := by
      refine Or.inl ⟨(b,1),⟨rfl,?_⟩,rfl⟩
      intro he
      obtain ⟨i,w,_,hw⟩ := mem_iUnion.mp he
      exact hn ⟨w,by rwa [Subsingleton.elim i 0] at hw⟩
    rw [h] at hb
    exact hb
  let f := fun b => T.cyl (b,0)
  have ef : IsEmbedding f := T.cylinder.comp (isEmbedding_graph continuous_const)
  refine ⟨f ∘ T.foot 0,ef.comp (T.framed 0).1,?_,?_⟩
  · rw [range_comp,sur.range_eq,image_univ]; rfl
  · intro z n s v x hx
    exact ((T.framed 0).2 z n s v x hx).trans (T.bottom _ n s (T.foot 0 ∘ v) x rfl)

theorem Trace.vacant_standard (T : Trace A S k q 0) (h : StandardEnd A T.high) :
    StandardEnd A T.low := by
  rw [T.vacant_high] at h
  exact StandardEnd.product _ T.cylinder (fun z => T.product z (by simp)) h

theorem Schedule.single_cap (D : Schedule A L ∅ S c)
    (hc : c (d+1) = 1) (hz : ∀ j < d+1, c j = 0) :
    StandardEnd A L := by
  have final : (D.trace (Fin.last (d+1))).high = ∅ := by
    rw [← D.face]
    apply eq_empty_of_forall_notMem
    intro x hx
    have ht := (D.after (Fin.last (d+1))).up ⟨x,hx⟩
    exact D.last.subset ht.property
  let rec step (j : ℕ) (hj : j < d+2) : StandardEnd A (D.trace ⟨j,hj⟩).low := by
    by_cases e : j = d+1
    · subst j
      have cap {q m} (hq : q = 0) (hm : m = 1) (T : Trace A S (d+1) q m)
          (ht : T.high = ∅) : StandardEnd A T.low := by
        subst q m
        exact T.cap ht
      exact cap (Nat.sub_self _) hc _ final
    · let i : Fin (d+1) := ⟨j,by omega⟩
      have hs := step (j+1) (by omega)
      change StandardEnd A (D.trace i.succ).low at hs
      rw [D.next] at hs
      have hh := StandardEnd.slab _ (D.regular _ (Or.inr (mem_range_self i.castSucc))).1 hs
      rw [D.face] at hh
      have vac {k q m} (hm : m = 0) (T : Trace A S k q m)
          (ht : StandardEnd A T.high) : StandardEnd A T.low := by
        subst m
        exact T.vacant_standard ht
      exact vac (hz j (by omega)) (D.trace i.castSucc) hh
  termination_by d+1-j
  rw [← D.start]
  apply StandardEnd.slab _ (D.regular _ (Or.inl rfl)).1
  rw [← D.first]
  exact step 0 (by omega)

theorem standard_of_duality (h :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d}
      {W : CornerManifold (d+1) X} {L U S c} (p : Sided W L U S c), SmoothSided p →
      ∃ r : Sided W U L S (dual d c),
        SmoothSided r ∧ DualMarks p r ∧
        ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t)) [CompactSpace X]
    {W : CornerManifold (d+1) X} (p : Sided W ∅ U S c) (hp : SmoothSided p)
    (hc : c 0 = 1) (hz : ∀ j > 0, c j = 0) :
    StandardEnd (cornerAtlas W) U := by
  obtain ⟨r,_⟩ := h p hp
  apply r.toSchedule.single_cap
  · simp [dual,hc]
  · intro j hj
    rw [dual,ite_eq_left hj.le]
    exact hz _ (by omega)

end IndexGeometry.TOP08.HandleBlockGeometry

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

theorem CollaredAtlas.turn (h : CollaredAtlas A L U S) : CollaredAtlas A U L S := by
  obtain ⟨hc,hd,⟨W,hw,he⟩,hy,hr⟩ := h
  refine ⟨hc,hd.symm,⟨W,hw,?_⟩,fun Y hY => hy Y hY.symm,?_⟩
  · simpa only [union_comm U L] using he
  · rwa [union_comm U L]

theorem JointCut.turn {Y B C : Set X} (h : JointCut A S Y B C) : JointCut A S Y C B := by
  obtain ⟨j,⟨hj,hsm⟩,hz,hs⟩ := h
  let J := Ioo (-1:ℝ) 1
  let neg : J → J := fun t => ⟨-t.val,by obtain ⟨h,k⟩ := t.property; constructor <;> linarith⟩
  have inv : Function.Involutive neg := fun t => Subtype.ext (neg_neg _)
  let e : J ≃ₜ J := ⟨⟨neg,neg,inv,inv⟩,by unfold neg; fun_prop,by unfold neg; fun_prop⟩
  let g := (Homeomorph.refl ↥Y).prodCongr e
  refine ⟨j ∘ g,⟨hj.comp g.isOpenEmbedding,?_⟩,?_,?_⟩
  · intro z n s f x _
    have flip (u : s → J) (hu : ambient Subtype.val s u x) :
        ambient Subtype.val s (neg ∘ u) x := by
      obtain ⟨V,ho,hx,v,hv,he⟩ := hu
      exact ⟨V,ho,hx,fun t => -v t,hv.neg,he.mono fun _ h => congrArg Neg.neg h⟩
    let u := Prod.snd ∘ f
    have hh : ambient Subtype.val s u x ↔ ambient Subtype.val s (neg ∘ u) x :=
      ⟨flip _,fun h => by simpa only [← Function.comp_assoc,inv.comp_self,Function.id_comp] using flip _ h⟩
    exact (and_congr Iff.rfl hh).trans (hsm _ n s (g ∘ f) x rfl)
  · intro z ht
    exact hz (g z) (show -z.2.val = 0 by rw [ht,neg_zero])
  · intro z
    obtain ⟨a,b,c⟩ := hs (g z)
    exact ⟨b.trans (neg_nonneg),a.trans (neg_nonpos),c⟩

open unitInterval in
theorem RunsOn.turn {Y Z Y' Z' : Type} {j : Y × I → X} {a b : I}
    {f : Z × I → X} {V : Set X} (h : RunsOn j a b f V)
    (e : Y' → Y) (g : Z' × I → X)
    (lines : ∀ z, (∀ t, f (z,t) ∈ range j) → ∃ w, ∀ t, g (w,t) = f (z,σ t)) :
    RunsOn (fun p : Y' × I => j (e p.1,σ p.2)) (σ b) (σ a) g V := by
  obtain ⟨hab,time,ht,hr,h0,h1,hs,hy⟩ := h
  refine ⟨strictAnti_symm hab,fun t => σ (time (σ t)),
    fun _ _ h => strictAnti_symm (ht (strictAnti_symm h)),?_,by simp [h1],by simp [h0],?_,?_⟩
  · ext t
    rw [mem_Icc, symm_le_comm, le_symm_comm, and_comm, ← mem_Icc, ← hr]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨σ s,by simp⟩
    · rintro ⟨s,hs⟩
      exact ⟨σ s,by simp [hs]⟩
  · intro t n s u x _
    have flip (v : s → I) : ambient Subtype.val s v x ↔ ambient Subtype.val s (σ ∘ v) x :=
      ⟨ProductRegion.symm_plot,fun h => by simpa [Function.comp_def] using ProductRegion.symm_plot h⟩
    exact (flip u).trans ((hs _ n s (σ ∘ u) x rfl).trans (flip _))
  · intro y
    obtain ⟨hv,z,hz⟩ := hy (e y)
    obtain ⟨w,hw⟩ := lines z (fun t => ⟨_,(hz t).symm⟩)
    refine ⟨fun t => (hv (σ t)).trans ?_,w,fun t => ?_⟩
    · rw [mem_Icc,mem_Icc,le_symm_comm,symm_le_comm,and_comm]
    · simp only [hw,hz,symm_symm]

theorem ProductRegion.strip (R : ProductRegion X) : StripReversed R R.reverse :=
  ⟨rfl,R.reverse_top,R.reverse_range,fun x => ⟨_,R.reverse_at x⟩⟩

open unitInterval

theorem ProductRegion.turn_run {Y Y' : Type} {j : Y × I → X} {a b : I}
    (R : ProductRegion X) (e : Y' → Y) (h : RunsOn j a b R.map (range R.map)) :
    RunsOn (fun p : Y' × I => j (e p.1,σ p.2)) (σ b) (σ a)
      R.reverse.map (range R.reverse.map) := by
  rw [R.reverse_range]
  exact h.turn e _ fun z _ => ⟨_,R.reverse_at z⟩

theorem Reversal.reindex {V : Set X} {T : Trace A S k q m} {R : Trace A S q k m}
    (h : Reversal V T R) {u v w : ℕ} (hu : u = q) (hv : v = k) (hw : w = m) :
    ∃ R' : Trace A S u v w, Reversal V T R' := by
  subst u v w
  exact ⟨_,h⟩

namespace Schedule
variable (D : Schedule A L U S c) (R : Levels A S (dual d c)) {V : Set X}
    (h : ∀ i, Reversal V (D.trace i.rev) (R i))

include h in
def turned : Schedule A U L S (dual d c) :=
  D.rebuild R (fun i => ⟨(h i).low,(h i).high,(h i).region⟩)

theorem turned_before (i : Fin (d+2)) :
    (D.turned R h).before i = (D.after i.rev).reverse := by
  cases i using Fin.cases with
  | zero => rw [before_zero,Fin.rev_zero]; rfl
  | succ i =>
    rw [before_succ,Fin.rev_succ]
    change (D.before i.castSucc.rev).reverse = _
    rw [Fin.rev_castSucc,before_succ]

theorem smooth_turn (hs : SmoothSchedule D) : SmoothSchedule (D.turned R h) := by
  refine ⟨hs.1.turn,fun i => (h i).rounded,(D.turned R h).regular,fun i => ?_⟩
  obtain ⟨lo,hi⟩ := hs.2.2.2 i.rev
  change JointCut A S (R i).low (range ((D.turned R h).before i).map) (R i).region ∧
    JointCut A S (R i).high (R i).region (range (D.before i.rev).reverse.map)
  rw [(h i).low,(h i).high,(h i).region,D.turned_before,
    ProductRegion.reverse_range,ProductRegion.reverse_range]
  exact ⟨hi.turn,lo.turn⟩
end Schedule

theorem ProductRegion.up_plot (B : ProductRegion X) (hb : B.regular A)
    {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} (f : s → ↥B.top) (x : s) :
    restricted A B.top s f x ↔ restricted A B.base s (B.up.symm ∘ f) x := by
  let g := B.up.symm ∘ f
  have e : (B.map ∘ fun t => (g t,(1:I))) = Subtype.val ∘ f :=
    funext fun t => congrArg Subtype.val (B.up.apply_symm_apply (f t))
  have eq := hb _ n s (fun t => (g t,1)) x rfl
  rw [e] at eq
  have ht : ambient Subtype.val s (fun _ => (1:I)) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,Filter.EventuallyEq.rfl⟩
  exact eq.symm.trans (and_iff_left ht)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000 in
theorem Sided.reflect {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (hp : SmoothSided p) (localRev : ∀ i, (p.trace i).Reflected) :
    ∃ r : Sided W U L S (dual d c), SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,σ t) := by
  obtain ⟨hs,j,hj,mj,nj,fj,sj,a,b,hB,hT,hP,hF⟩ := hp
  haveI : CompactSpace X := hs.1.1
  haveI : CompactSpace ↥p.sideBase := by
    obtain ⟨N,f,hc,hf,hr,_,hb⟩ := (hs.1.2.2.2.1 L (Or.inl rfl)).1
    have compact : IsCompact (f '' (f ⁻¹' S)) := by
      rw [hb]
      exact (SmoothManifolds.isClosed_intrinsicBoundary N.smooth).isCompact.image hf.continuous
    rw [image_preimage_eq_range_inter,hr,← p.base_eq] at compact
    exact isCompact_iff_compactSpace.mp compact
  have ex (i : Fin (d+2)) :
      ∃ R : Trace (cornerAtlas W) S i.val (d+1-i.val) (dual d c i.val),
        Reversal (range j) (p.trace i.rev) R := by
    have sat (z : (p.trace i.rev).N.X × I) (hz : (p.trace i.rev).cyl z ∈ range j) :
        ∀ t, (p.trace i.rev).cyl (z.1,t) ∈ range j := by
      obtain ⟨⟨y,s⟩,he⟩ := hz
      obtain ⟨_,time,_,hr,_,_,_,hy⟩ := (hT i.rev).1
      obtain ⟨hv,w,hw⟩ := hy y
      have ht := (hv s).mp (by rw [he]; exact Or.inl ⟨z,rfl⟩)
      rw [← hr] at ht
      obtain ⟨u,rfl⟩ := ht
      have ew := congrArg Prod.fst ((p.trace i.rev).cylinder.injective ((hw u).trans he))
      change w = z.1 at ew
      rw [← ew]
      exact fun t => ⟨_,(hw t).symm⟩
    obtain ⟨R,hR⟩ := localRev i.rev _ (isCompact_range hj.continuous) (hT i.rev).2 sat
    have hq : i.rev.val = d+1-i.val := by simp [Fin.rev]
    exact hR.reindex (by omega) hq.symm (by rw [dual,ite_eq_left (by omega),hq])
  choose R hR using ex
  let B : ProductRegion X := ⟨p.sideBase,p.sideMap,p.sideEmb,p.fixed⟩
  have reg : B.regular (cornerAtlas W) := p.smooth
  let r : Sided W U L S (dual d c) := {
    toSchedule := p.toSchedule.turned R hR
    sideBase := B.reverse.base
    sideMap := B.reverse.map
    sideEmb := B.reverse.emb
    base_eq := p.end_eq
    fixed := B.reverse.zero
    end_eq := B.reverse_top.trans p.base_eq
    side_eq := B.reverse_range.trans p.side_eq
    smooth := B.reverse_regular reg
    ends := p.ends.symm
    depth := fun a ha x hx => by simpa only [union_comm U L] using p.depth a ha x hx }
  refine ⟨r,⟨p.toSchedule.smooth_turn R hR hs,?_⟩,⟨(p.after _).strip,?_⟩,
    fun x => ⟨_,B.reverse_at x⟩⟩
  · let e := B.up.symm.prodCongr (Homeomorph.refl I)
    let g := e.prodCongr symmHomeomorph
    have rg : range (j ∘ g) = range j := by rw [range_comp,g.surjective.range_eq,image_univ]
    refine ⟨j ∘ g,hj.comp g.isEmbedding,?_,by rw [rg]; exact nj,?_,?_,
      fun i => σ (b i.rev),fun i => σ (a i.rev),?_,?_,?_,?_⟩
    · intro z n s f x _
      let u := Prod.snd ∘ f
      have hu : ambient Subtype.val s u x ↔ ambient Subtype.val s (σ ∘ u) x :=
        ⟨ProductRegion.symm_plot,fun v => by simpa [Function.comp_def] using ProductRegion.symm_plot v⟩
      exact (and_congr (and_congr (B.up_plot reg (Prod.fst ∘ Prod.fst ∘ f) x)
        Iff.rfl) hu).trans (mj _ n s (g ∘ f) x rfl)
    · intro x t
      exact fj (B.up.symm x) (σ t)
    · intro z
      obtain ⟨s,l,u⟩ := sj (g z)
      exact ⟨s,u.trans symm_eq_one,l.trans symm_eq_zero⟩
    · have h := (p.after _).turn_run e hF
      rw [symm_one] at h
      simp only [Fin.rev_zero]
      exact h
    · intro i
      refine ⟨?_,?_⟩
      · change RunsOn _ _ _ (R i).cyl (R i).region
        rw [(hR i).region]
        exact (hT i.rev).1.turn e _ (hR i).lines
      · intro l; exact ((hR i).away l).mono_left rg.subset
    · intro i
      change RunsOn _ _ _ (p.toSchedule.before i.castSucc.rev).reverse.map
        (range (p.toSchedule.before i.castSucc.rev).reverse.map)
      rw [Fin.rev_castSucc, Schedule.before_succ]
      simp only [Fin.rev_castSucc,Fin.rev_succ]
      exact (p.after _).turn_run e (hP i.rev)
    · change RunsOn _ _ _ (p.toSchedule.before (Fin.last (d+1)).rev).reverse.map
        (range (p.toSchedule.before (Fin.last (d+1)).rev).reverse.map)
      rw [Fin.rev_last,Schedule.before_zero]
      have h := p.initial.turn_run e hB
      rw [symm_zero] at h
      simp only [Fin.rev_last]
      exact h
  · intro i
    change StripReversed (p.toSchedule.before i) (p.toSchedule.before i.rev.rev).reverse ∧
      ∃ T : Trace (cornerAtlas W) S (d+1-i.val) i.val (c i.val),
        HEq (R i.rev) T ∧ FacesReversed (p.trace i) T
    rw [Fin.rev_rev]
    refine ⟨(p.toSchedule.before i).strip,?_⟩
    have hf := (hR i.rev).faces
    rw [Fin.rev_rev] at hf
    exact hf

namespace Trace
variable (T : Trace A S k q 0)

theorem vacant_faces : FacesReversed T T.vacantReverse := by
  obtain ⟨l,h,r⟩ := T.vacant_ends
  refine ⟨r,l,h,?_,?_,?_,Equiv.refl _,fun i => Fin.elim0 i⟩
  · intro x y
    change T.cyl (x.val,1) = T.cyl (y.val,σ 0) ↔ T.cyl (y.val,σ 1) = T.cyl (x.val,0)
    rw [symm_zero,symm_one,T.cylinder.injective.eq_iff,T.cylinder.injective.eq_iff]
    exact ⟨fun h => Prod.ext (congrArg Prod.fst h).symm rfl, fun h => Prod.ext (congrArg Prod.fst h).symm rfl⟩
  · intro x
    exact ⟨⟨x.val,by simp [keptSet]⟩,by change _ = T.cyl (x.val,σ 0); rw [symm_zero]⟩
  · intro y
    exact ⟨⟨y.val,by simp [keptSet]⟩,by change T.cyl (y.val,σ 1) = _; rw [symm_one]⟩

def vacantReplacement : T.vacantReverse.Replacement where
  M := T.N
  compact := T.compact
  upper x := T.cyl (x,0)
  emb := T.cylinder.comp (isEmbedding_graph continuous_const)
  image := T.vacant_ends.2.1.symm
  smooth := T.bottom
  side := Set.ext fun x => T.fixed (x,0)
  keep := Subtype.val
  insert := Fin.elim0
  kept := IsEmbedding.subtypeVal
  inserted i := Fin.elim0 i
  apart i := Fin.elim0 i
  keepSmooth _ _ _ _ _ _ := Iff.rfl
  insertSmooth i := Fin.elim0 i
  meet _ i := Fin.elim0 i
  quotientMap := by
    let f : T.N.X → ↥T.vacantReverse.keptSet := fun x => ⟨x,by simp [keptSet]⟩
    have hf : Continuous f := continuous_id.subtype_mk _
    have hc : Continuous (Function.uncurry (Fin.elim0 : Fin 0 → Wall k q → T.N.X)) :=
      continuous_of_discreteTopology
    apply IsQuotientMap.of_comp (continuous_inl.comp hf) (continuous_subtype_val.sumElim hc)
    exact IsQuotientMap.id
  oldEnd x := by change _ = T.cyl (x.val,σ 1); rw [symm_one]
  newEnd i := Fin.elim0 i
  width := 1
  pos := one_pos
  seam := Fin.elim0
  product i := Fin.elim0 i
  center i := Fin.elim0 i
  sides i := Fin.elim0 i

theorem vacant_rounded (h : Rounded T) : Rounded T.vacantReverse := by
  obtain ⟨C⟩ := h
  refine ⟨{
    dim := (Nat.add_comm q k).trans C.dim
    H := T.vacantReplacement
    rimChart := fun i => Fin.elim0 i
    original := fun z _ _ => T.vacantReverse.product z (by simp)
    added := fun i => Fin.elim0 i
    glue := fun i => Fin.elim0 i
    tube := fun i => Fin.elim0 i
    room := fun i => Fin.elim0 i
    collared := fun i => Fin.elim0 i
    apart := fun i => Fin.elim0 i
    inside := fun i => Fin.elim0 i
    localize := fun i => Fin.elim0 i
    separate := fun i => Fin.elim0 i
    start := C.finish
    finish := C.start
    bottom := by rw [T.vacant_ends.1,T.vacant_ends.2.2]; exact C.top
    top := by rw [T.vacant_ends.2.1,T.vacant_ends.2.2]; exact C.bottom
    exterior := ?_ }⟩
  obtain ⟨a,ha,hs,hx⟩ := C.exterior
  refine ⟨a,ha,hs,fun x _ t => ?_⟩
  obtain ⟨⟨y,hy,fy⟩,z,hz,fz⟩ := hx x (by simp) t
  change (∃ w : ↥C.finish.base, w.val = T.cyl (x,σ 0) ∧
    ∀ u : I, u.val = a*t.val → C.finish.map (w,t) = T.cyl (x,σ u)) ∧
    ∃ w : ↥C.start.base, w.val = T.cyl (x,σ 1) ∧
    ∀ u : I, u.val = 1-a*t.val → C.start.map (w,t) = T.cyl (x,σ u)
  rw [symm_zero,symm_one]
  exact ⟨⟨z,hz,fun u hu => fz _ (by change 1-u.val = _; rw [hu])⟩,
    y,hy,fun u hu => fy _ (by change 1-u.val = _; rw [hu]; ring)⟩

theorem vacant_reflected (h : Rounded T) : T.Reflected := by
  intro V _ _ _
  exact ⟨T.vacantReverse,T.vacant_ends.1,T.vacant_ends.2.1,T.vacant_ends.2.2,
    T.vacant_rounded h,⟨_,HEq.rfl,T.vacant_faces⟩,fun z _ => ⟨z,fun _ => rfl⟩,fun i => Fin.elim0 i⟩
end Trace

theorem Sided.reflect_vacant {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (hp : SmoothSided p) (hc : ∀ i : Fin (d+2), c i.val = 0) :
    ∃ r : Sided W U L S (dual d c), SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,σ t) := by
  apply p.reflect hp
  intro i
  have aux {n} (e : n = 0) (T : Trace (cornerAtlas W) S i.val (d+1-i.val) n)
      (h : Rounded T) : T.Reflected := by
    subst n
    exact T.vacant_reflected h
  exact aux (hc i) _ (hp.1.2.1 i)

namespace Trace
variable {T : Trace A S k q m} (H : T.Replacement)

theorem Replacement.interior_insert (i : Fin m) :
    Disjoint (range (H.insert i)) (boundary H.M.smooth) := by
  rw [← H.side]
  apply disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ hy
  change H.upper (H.insert i y) ∈ S at hy
  rw [H.newEnd] at hy
  exact disjoint_left.mp (T.away i) ⟨_,rfl⟩ hy

theorem Replacement.reverse_kept :
    range H.keep = (⋃ i, H.insert i '' {z | ‖z.2.val‖ < 1})ᶜ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ hy
    obtain ⟨i,w,hw,e⟩ := mem_iUnion.mp hy
    obtain ⟨z,_,rfl⟩ := (H.meet x i w).mp e.symm
    exact (not_lt_of_ge z.1.property.ge) hw
  · intro hy
    obtain ⟨x,rfl⟩ := H.quotientMap.surjective y
    cases x with
    | inl x => exact ⟨x,rfl⟩
    | inr p =>
      rcases p with ⟨i,u,v⟩
      have eq : ‖v.val‖ = 1 := v.property.eq_or_lt.resolve_right fun ht =>
        hy (mem_iUnion.mpr ⟨i,(u,v),ht,rfl⟩)
      let z : Rim k q := (⟨v.val,eq⟩,u)
      have hz : T.foot i (rim z) ∈ T.keptSet := by
        intro he
        obtain ⟨j,w,hw,hj⟩ := mem_iUnion.mp he
        by_cases hij : i = j
        · subst j
          obtain rfl := (T.framed i).1.injective hj
          exact (not_lt_of_ge u.property.ge) hw
        exact disjoint_left.mp (T.apart hij) ⟨_,rfl⟩ ⟨_,hj⟩
      exact ⟨⟨_,hz⟩,(H.meet _ _ _).mpr ⟨z,rfl,rfl⟩⟩


theorem protected_enlargement [T2Space X] (C : AttachmentCharts T)
    (V : Set X) (hv : IsCompact V) (hd : ∀ i, Disjoint V (range (T.disk i)))
    (sat : ∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) :
    ∃ E : T.Enlargement, ∀ i, E.footprint i ⊆ C.tube i ∧ Disjoint V (E.block i) := by
  let f := fun x => T.cyl (x,1)
  have hf : Continuous f := T.cylinder.continuous.comp (continuous_id.prodMk continuous_const)
  let U := fun i => C.tube i ∩ f ⁻¹' Vᶜ
  have hu (i) : IsOpen (U i) ∧ range (T.foot i) ⊆ U i := by
    refine ⟨(C.room i).1.inter (hv.isClosed.isOpen_compl.preimage hf),
      subset_inter (C.room i).2 ?_⟩
    rintro _ ⟨w,rfl⟩ h
    exact disjoint_left.mp (hd i) h
      ⟨wall w,((T.glue i _ _).mpr ⟨w,rfl,rfl⟩).symm⟩
  have hs (i) : U i ⊆ closure (C.tube i) := inter_subset_left.trans subset_closure
  obtain ⟨E,he⟩ := Widen.enlarge_in T C.dim U hu
    (fun i j h => (C.apart h).mono (hs i) (hs j))
  refine ⟨E,fun i => ⟨(he i).trans inter_subset_left,disjoint_left.mpr ?_⟩⟩
  rintro x hx (⟨z,hz,rfl⟩|h)
  · exact (he i hz).2 (sat z hx 1)
  · exact disjoint_left.mp (hd i) hx h

end Trace
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace
open JointTopology HandleData Set Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X}
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

def innerDisk (p : Handle k q) : Handle k q :=
  (⟨(1/2:ℝ) • p.1.val,by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [p.1.property]⟩,p.2)

def outerDisk (p : Wall k q × I) : Handle k q :=
  (⟨(1-p.2.val/2) • p.1.1.val,by
    rw [norm_smul,p.1.1.property,Real.norm_of_nonneg (by linarith [p.2.property.2] : 0 ≤ 1-p.2.val/2)]
    linarith [p.2.property.1]⟩,p.1.2)

lemma outer_norm (p : Wall k q × I) :
    ‖(outerDisk p).1.val‖ = 1-p.2.val/2 := by
  change ‖(1-p.2.val/2) • p.1.1.val‖ = _
  rw [norm_smul,p.1.1.property,mul_one,Real.norm_of_nonneg (by linarith [p.2.property.2])]

theorem halves_surjective :
    Function.Surjective (Sum.elim (@innerDisk k q) outerDisk) := by
  rintro ⟨x,y⟩
  by_cases h : ‖x.val‖ ≤ 1/2
  · let u : Disk k := ⟨(2:ℝ) • x.val,by rw [norm_smul]; norm_num; linarith⟩
    refine ⟨.inl (u,y),Prod.ext (Subtype.ext ?_) rfl⟩
    change (1/2:ℝ) • (2:ℝ) • x.val = x.val
    rw [smul_smul]; norm_num
  · have hp : 0 < ‖x.val‖ := by linarith
    let u : Sphere k := ⟨‖x.val‖⁻¹ • x.val,by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x.val‖⁻¹),inv_mul_cancel₀ hp.ne']⟩
    let t : I := ⟨2*(1-‖x.val‖),by constructor <;> linarith [x.property]⟩
    refine ⟨.inr ((u,y),t),Prod.ext (Subtype.ext ?_) rfl⟩
    change (1-t.val/2) • ‖x.val‖⁻¹ • x.val = x.val
    rw [show 1-t.val/2 = ‖x.val‖ by dsimp [t]; ring,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem inner_inj : Function.Injective (@innerDisk k q) := by
  intro a b h
  exact Prod.ext (Subtype.ext (smul_right_injective (V k) (by norm_num : (1/2:ℝ) ≠ 0)
    (congrArg (fun p : Handle k q => p.1.val) h))) (show (innerDisk a).2 = (innerDisk b).2 from congrArg Prod.snd h)

theorem outer_inj : Function.Injective (@outerDisk k q) := by
  rintro ⟨w,t⟩ ⟨v,s⟩ h
  have e := congrArg (fun p : Handle k q => ‖p.1.val‖) h
  rw [outer_norm,outer_norm] at e
  have ts : t = s := Subtype.ext (by dsimp at e; linarith)
  subst s
  exact Prod.ext (Prod.ext (Subtype.ext (smul_right_injective (V k)
    (by linarith [t.property.2] : 1-t.val/2 ≠ 0)
    (congrArg (fun p : Handle k q => p.1.val) h))) (show (outerDisk (w,t)).2 = (outerDisk (v,t)).2 from congrArg Prod.snd h)) rfl

theorem halves_meet (p : Wall k q × I) (z : Handle k q) :
    outerDisk p = innerDisk z ↔ p.2 = 1 ∧ wall p.1 = z := by
  rcases p with ⟨w,t⟩
  have e : outerDisk (w,1) = innerDisk (wall w) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1-(1:ℝ)/2) • w.1.val = (1/2:ℝ) • w.1.val
    norm_num
  constructor
  · intro h
    have hn := outer_norm (w,t)
    rw [h] at hn
    change ‖(1/2:ℝ) • z.1.val‖ = 1-t.val/2 at hn
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hn
    have ht : t = 1 := Subtype.ext (show t.val = 1 by linarith [z.1.property,t.property.2])
    subst t
    exact ⟨rfl,inner_inj (e.symm.trans h)⟩
  · rintro ⟨ht,rfl⟩
    change t = 1 at ht
    subst t
    exact e

/-- Parametrize the full incoming collar over a foot by the outer annulus.
This also works when the attaching sphere is empty. -/
theorem exists_stretched [T2Space X] (T : Trace A S k q m) (i : Fin m) :
    ∃ b, T.Stretched i b := by
  let f := Sum.elim (@innerDisk k q) outerDisk
  let a := fun p : Wall k q × I => T.cyl (T.foot i p.1,p.2)
  let g := Sum.elim (T.disk i) a
  have cf : Continuous f := by unfold f innerDisk outerDisk; fun_prop
  have ca : Continuous a :=
    T.cylinder.continuous.comp (((T.framed i).1.continuous.comp continuous_fst).prodMk continuous_snd)
  have cg : Continuous g := continuous_sumElim.mpr ⟨(T.disks i).continuous,ca⟩
  have ia : Function.Injective a :=
    T.cylinder.injective.comp (Function.Injective.prodMap (T.framed i).1.injective Function.injective_id)
  have meet (p : Wall k q × I) (z : Handle k q) :
      outerDisk p = innerDisk z ↔ a p = T.disk i z := by
    rw [halves_meet]
    unfold a
    rw [T.glue]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨p.1,Prod.ext rfl h,e⟩
    · rintro ⟨w,h,e⟩
      have he : p.1 = w := (T.framed i).1.injective (congrArg Prod.fst h)
      exact ⟨congrArg Prod.snd h,he.symm ▸ e⟩
  have kernel (x y) : f x = f y ↔ g x = g y := by
    cases x <;> cases y
    · exact inner_inj.eq_iff.trans (T.disks i).injective.eq_iff.symm
    · exact eq_comm.trans ((meet _ _).trans eq_comm)
    · exact meet _ _
    · exact outer_inj.eq_iff.trans ia.eq_iff.symm
  have sur : Function.Surjective f := halves_surjective
  choose s hs using sur
  have sur : Function.Surjective f := halves_surjective
  let b := g ∘ s
  have hb (x) : b (f x) = g x := (kernel _ _).mp (hs _)
  have cb : Continuous b :=
    (cf.isClosedMap.isQuotientMap cf sur).continuous_iff.mpr
      (show Continuous (b ∘ f) from cg.congr fun x => (hb x).symm)
  have ib : Function.Injective b := by
    intro x y h
    exact (hs x).symm.trans (((kernel (s x) (s y)).mpr h).trans (hs y))
  refine ⟨b,(cb.isClosedEmbedding ib).isEmbedding,?_,?_,?_⟩
  · intro x y z h
    have e : (x,z) = innerDisk (y,z) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change x.val = (1/2:ℝ) • y.val
      rw [h,smul_smul]; norm_num
    rw [e]
    exact hb (.inl (y,z))
  · intro x w t h
    rw [show (x,w.2) = outerDisk (w,t) from Prod.ext (Subtype.ext h) rfl]
    exact hb (.inr (w,t))
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨p,rfl⟩ := sur z
      rw [hb]
      cases p with
      | inl u => exact Or.inr ⟨u,rfl⟩
      | inr u => exact Or.inl ⟨_,⟨u.1,rfl⟩,rfl⟩
    · rintro (⟨⟨y,t⟩,⟨w,hw⟩,rfl⟩|⟨z,rfl⟩)
      · change T.foot i w = y at hw
        subst y
        exact ⟨_,hb (.inr (w,t))⟩
      · exact ⟨_,hb (.inl z)⟩


private def shrink (t : I) (x : Disk k) : Disk k :=
  ⟨t.val • x.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_left x.property t.property.1).trans (by simpa using t.property.2)⟩

private lemma shrink_norm (t : I) (x : Disk k) :
    ‖(shrink t x).val‖ = t.val * ‖x.val‖ := by
  simp only [shrink,norm_smul,Real.norm_of_nonneg t.property.1]

private lemma shrink_rep (t : I) (x : Disk k) (h : ‖x.val‖ < t.val) :
    ∃ y, shrink t y = x := by
  have ht := lt_of_le_of_lt (norm_nonneg _) h
  refine ⟨⟨t.val⁻¹ • x.val,?_⟩,Subtype.ext (smul_inv_smul₀ ht.ne' x.val)⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_one]
  exact h.le

/-- Alexander's construction by compact descent, including at time zero. -/
private theorem alexander (e : Disk k ≃ₜ Disk k)
    (he : ∀ x, ‖x.val‖ = 1 → e x = x) :
    ∃ H : I × Disk k → Disk k, Continuous H ∧
      (∀ t x, H (t,shrink t x) = shrink t (e x)) ∧
      ∀ t x, t.val ≤ ‖x.val‖ → H (t,x) = x := by
  let B : Set (I × Disk k) := {z | z.1.val ≤ ‖z.2.val‖}
  have cl : IsClosed B := isClosed_le (by fun_prop) (by fun_prop)
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp cl.isCompact
  let f : (I × Disk k) ⊕ ↥B → I × Disk k :=
    Sum.elim (fun p => (p.1,shrink p.1 p.2)) Subtype.val
  let g : (I × Disk k) ⊕ ↥B → Disk k :=
    Sum.elim (fun p => shrink p.1 (e p.2)) (fun p => p.val.2)
  have cf : Continuous f := by unfold f shrink; fun_prop
  have cg : Continuous g := by unfold g shrink; fun_prop
  have sur : Function.Surjective f := by
    rintro ⟨t,x⟩
    rcases le_or_gt t.val ‖x.val‖ with h|h
    · exact ⟨.inr ⟨(t,x),h⟩,rfl⟩
    obtain ⟨y,rfl⟩ := shrink_rep t x h
    exact ⟨.inl (t,y),rfl⟩
  have cross (p : I × Disk k) (b : ↥B) (h : f (.inl p) = f (.inr b)) :
      g (.inl p) = g (.inr b) := by
    rcases p with ⟨t,x⟩
    rcases b with ⟨b,hb⟩
    change (t,shrink t x) = b at h
    subst b
    change t.val ≤ ‖(shrink t x).val‖ at hb
    rw [shrink_norm] at hb
    change shrink t (e x) = shrink t x
    rcases t.property.1.eq_or_lt with ht|ht
    · exact Subtype.ext (by simp [shrink,← ht])
    rw [he x (le_antisymm x.property (by nlinarith))]
  have fac (u v) (h : f u = f v) : g u = g v := by
    rcases u with ⟨t,x⟩|b <;> rcases v with ⟨s,y⟩|c
    · change (t,shrink t x) = (s,shrink s y) at h
      obtain ⟨rfl,hxy⟩ := Prod.mk.inj h
      change shrink t (e x) = shrink t (e y)
      by_cases ht : t.val = 0
      · exact Subtype.ext (by simp [shrink,ht])
      have xy : x = y := Subtype.ext (smul_right_injective (V k) ht
        (congrArg Subtype.val hxy))
      rw [xy]
    · exact cross _ _ h
    · exact (cross _ _ h.symm).symm
    · exact congrArg Prod.snd (show b.val = c.val from h)
  choose s hs using (show Function.Surjective f from sur)
  let H := g ∘ s
  have eq (p) : H (f p) = g p := fac _ _ (hs _)
  exact ⟨H,(cf.isClosedMap.isQuotientMap cf sur).continuous_iff.mpr
    (cg.congr fun p => (eq p).symm),fun t x => eq (.inl (t,x)),
    fun t x h => eq (.inr ⟨(t,x),h⟩)⟩

theorem compare_disks {V : Set X} {f g : Disk k → X} (hf : IsEmbedding f)
    (hg : IsEmbedding g) (hr : range g = range f) (hv : range f ⊆ V)
    (hb : ∀ x, ‖x.val‖ = 1 → g x = f x) :
    DiskComparison V f g := by
  let e := hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hf.toHomeomorph.symm)
  have eq (x) : f (e x) = g x :=
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (hg.toHomeomorph x)))
  have he (x) (h : ‖x.val‖ = 1) : e x = x := hf.injective ((eq x).trans (hb x h))
  obtain ⟨H,ch,inside,outside⟩ := alexander e he
  obtain ⟨J,_,ji,jo⟩ := alexander e.symm (fun x h => e.symm_apply_eq.mpr (he x h).symm)
  refine ⟨f ∘ H,hf.continuous.comp ch,(range_comp_subset_range H f).trans hv,?_,?_,?_⟩
  · intro t
    have inv : Function.LeftInverse (fun x => J (t,x)) (fun x => H (t,x)) := by
      intro x
      change J (t,H (t,x)) = x
      rcases le_or_gt t.val ‖x.val‖ with h|h
      · rw [outside t x h,jo t x h]
      obtain ⟨y,rfl⟩ := shrink_rep t x h
      rw [inside,ji,e.symm_apply_apply]
    exact hf.comp ((ch.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
      inv.injective).isEmbedding
  · intro x
    change f (H (0,x)) = _ ∧ f (H (1,x)) = _
    have one (y : Disk k) : shrink 1 y = y := Subtype.ext (one_smul ℝ y.val)
    have h := inside 1 x
    rw [one,one] at h
    rw [outside 0 x (norm_nonneg _),h,eq]
    exact ⟨rfl,rfl⟩
  · intro t x hx
    exact congrArg f (outside t x (hx.symm ▸ t.property.2))


def extendedCore (T : Trace A S k q m) (i : Fin m) : Set X :=
  range (fun x => T.disk i (LayerData.axis k q x)) ∪
  range (fun p : Sphere k × I => T.cyl (T.foot i (p.1,⟨0,by simp⟩),p.2))

theorem stretched_core {T : Trace A S k q m} {i} {b} (h : T.Stretched i b) :
    range (b ∘ LayerData.axis k q) = T.extendedCore i := by
  have left (x : Disk k) : b (LayerData.axis k q (innerDisk (LayerData.axis k q x)).1) =
      T.disk i (LayerData.axis k q x) := by
    apply h.2.1
    change x.val = (2:ℝ) • (1/2:ℝ) • x.val
    rw [smul_smul]; norm_num
  have right (p : Sphere k × I) :
      b (LayerData.axis k q (outerDisk ((p.1,(⟨0,by simp⟩ : Disk q)),p.2)).1) =
        T.cyl (T.foot i (p.1,⟨0,by simp⟩),p.2) := h.2.2.1 (outerDisk ((p.1,(⟨0,by simp⟩ : Disk q)),p.2)).1 (p.1,⟨0,by simp⟩) p.2 rfl
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := halves_surjective (LayerData.axis k q x)
    have he := congrArg Prod.fst hz
    cases z with
    | inl z =>
      change (innerDisk (LayerData.axis k q z.1)).1 = x at he
      subst x
      exact Or.inl ⟨z.1,(left _).symm⟩
    | inr z =>
      change (outerDisk ((z.1.1,(⟨0,by simp⟩ : Disk q)),z.2)).1 = x at he
      subst x
      exact Or.inr ⟨(z.1.1,z.2),(right _).symm⟩
  · rintro (⟨x,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,left x⟩
    · exact ⟨_,right p⟩

theorem axis_of_range [T2Space X] {l} (T : Trace A S k q m) (R : Trace A S q k l)
    (i : Fin m) (j : Fin l)
    (face : ∀ w, T.cyl (T.foot i w,0) = R.disk j (SurgeryData.free w))
    (axis : range (fun x => R.disk j (LayerData.axis k q x).swap) = T.extendedCore i) :
    AxisMatch T R i j := by
  obtain ⟨b,h⟩ := T.exists_stretched i
  refine ⟨b,h,compare_disks (V := T.region) (h.1.comp (isEmbedding_graph continuous_const))
    ((R.disks j).comp ((Homeomorph.prodComm _ _).isEmbedding.comp
      (isEmbedding_graph continuous_const))) (axis.trans (stretched_core h).symm) ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    have hx := h.2.2.2.subset (mem_range_self (f := b) (LayerData.axis k q x))
    rcases hx with ⟨z,_,hz⟩|hz
    · exact Or.inl ⟨z,hz⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i,hz⟩)
  · intro x hx
    let w : Wall k q := (⟨x.val,hx⟩,⟨0,by simp⟩)
    exact (face w).symm.trans (h.2.2.1 x w 0 (by simp [w])).symm


/-- The bottom identification and the foot equations determine the
exterior of the reverse presentation, including the rims. -/
theorem kept_relation {T : Trace A S k q m} (H : T.Replacement)
    (R : Trace A S q k m) (lo : R.low = T.high)
    (foot : ∀ i w, R.cyl (R.foot i w,0) = T.disk i (SurgeryData.free w)) :
    (∀ x : ↥T.keptSet, ∃ y : ↥R.keptSet, T.cyl (x.val,1) = R.cyl (y.val,0)) ∧
    ∀ y : ↥R.keptSet, ∃ x : ↥T.keptSet, T.cyl (x.val,1) = R.cyl (y.val,0) := by
  constructor
  · intro x
    have h : H.upper (H.keep x) ∈ R.low := by rw [lo,← H.image]; exact mem_range_self _
    obtain ⟨y,hy⟩ := h
    have ky : y ∈ R.keptSet := by
      intro bad
      obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp bad
      have eq := H.emb.injective (hy.symm.trans ((foot i w).trans (H.newEnd i w).symm))
      have hx : H.keep x ∈ range H.keep := mem_range_self _
      rw [H.reverse_kept] at hx
      exact hx (mem_iUnion.mpr ⟨i,w,hw,eq.symm⟩)
    exact ⟨⟨y,ky⟩,(H.oldEnd x).symm.trans hy.symm⟩
  · intro y
    have h : R.cyl (y.val,0) ∈ range H.upper := by rw [H.image,← lo]; exact ⟨y.val,rfl⟩
    obtain ⟨z,hz⟩ := h
    have kx : z ∈ range H.keep := by
      rw [H.reverse_kept]
      intro bad
      obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp bad
      have eq := R.cylinder.injective ((foot i w).trans ((H.newEnd i w).symm.trans hz))
      exact y.property (mem_iUnion.mpr ⟨i,w,hw,congrArg Prod.fst eq⟩)
    obtain ⟨x,rfl⟩ := kx
    exact ⟨x,(H.oldEnd x).symm.trans hz⟩

theorem faces_of_axes [T2Space X] {T : Trace A S k q m} (H : T.Replacement)
    (R : Trace A S q k m) (reg : R.region = T.region) (lo : R.low = T.high)
    (hi : R.high = T.low)
    (foot : ∀ i w, R.cyl (R.foot i w,0) = T.disk i (SurgeryData.free w))
    (free : ∀ i w, T.cyl (T.foot i w,0) = R.disk i (SurgeryData.free w))
    (outside : ∀ x : ↥T.keptSet, ∀ y : ↥R.keptSet,
      T.cyl (x.val,1) = R.cyl (y.val,0) → R.cyl (y.val,1) = T.cyl (x.val,0))
    (core : ∀ i, range (fun x => R.disk i (LayerData.axis k q x).swap) = T.extendedCore i)
    (cocore : ∀ i, range (fun x => T.disk i (LayerData.axis q k x).swap) = R.extendedCore i) :
    FacesReversed T R := by
  obtain ⟨a,b⟩ := kept_relation H R lo foot
  refine ⟨reg,lo,hi,fun x y => ⟨outside x y,?_⟩,a,?_,Equiv.refl _,fun i =>
    ⟨foot i,free i,axis_of_range T R i i (free i) (core i),
      axis_of_range R T i i (foot i) (cocore i)⟩⟩
  · intro h
    obtain ⟨z,hz⟩ := a x
    have e : y = z := Subtype.ext (congrArg Prod.fst
      (R.cylinder.injective (h.trans (outside x z hz).symm)))
    exact e.symm ▸ hz
  · intro y
    obtain ⟨x,hx⟩ := b y
    exact ⟨x,outside x y hx⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Trace

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Birth
open JointTopology HandleData Set Topology Filter unitInterval
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X}
variable {T : Trace A S 0 q m} (H : T.Replacement)
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

theorem noSphere (x : Sphere 0) : False := by
  have h := x.property
  rw [Subsingleton.elim x.val 0,norm_zero] at h
  exact zero_ne_one h

theorem old (x : T.N.X) : x ∈ T.keptSet := by
  intro bad
  obtain ⟨_,w,_⟩ := mem_iUnion.mp bad
  exact noSphere w.1

def base (x : T.N.X) := H.keep ⟨x,old x⟩

theorem inject : Function.Injective (Sum.elim (base H) (Function.uncurry H.insert)) := by
  rintro (x|⟨i,u⟩) (y|⟨j,v⟩) h
  · exact congrArg Sum.inl (congrArg Subtype.val (H.kept.injective h))
  · obtain ⟨z,_⟩ := (H.meet ⟨x,old x⟩ j v).mp h
    exact (noSphere z.1).elim
  · obtain ⟨z,_⟩ := (H.meet ⟨y,old y⟩ i u).mp h.symm
    exact (noSphere z.1).elim
  · have e : i = j := by
      by_contra ne
      exact disjoint_left.mp (H.apart ne) ⟨u,rfl⟩ ⟨v,h.symm⟩
    subst j
    rw [(H.inserted i).injective (show H.insert i u = H.insert i v from h)]

def split : T.N.X ⊕ (Fin m × Wall q 0) ≃ₜ H.M.X := by
  let f := Sum.elim (base H) (Function.uncurry H.insert)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨p|p,rfl⟩ := H.quotientMap.surjective x
    · exact ⟨.inl p.val,rfl⟩
    · exact ⟨.inr p,rfl⟩
  have co : Continuous f := (H.kept.continuous.comp (continuous_id.subtype_mk (old (T := T)))).sumElim
    (continuous_prod_of_discrete_left.mpr (fun i => (H.inserted i).continuous))
  letI := T.compact
  letI := H.M.smooth.topologicalManifold.hausdorff
  exact (Equiv.ofBijective f ⟨inject H,sur⟩).toHomeomorphOfContinuousClosed co co.isClosedMap

theorem casesUpper (y : H.M.X) :
    (∃ x, base H x = y) ∨ ∃ i w, H.insert i w = y := by
  obtain ⟨x|⟨i,w⟩,rfl⟩ := (split H).surjective y
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨i,w,rfl⟩

def outer (T : Trace A S 0 q m) (i : Fin m) (p : Wall q 0 × I) :=
  T.disk i (outerDisk p).swap

def cap (T : Trace A S 0 q m) (i : Fin m) (p : Handle q 0) :=
  T.disk i (innerDisk p).swap

def cyl (p : H.M.X × I) : X :=
  Sum.elim (fun x => T.cyl (x,σ p.2))
    (fun z => outer T z.1 (z.2,p.2)) ((split H).symm p.1)

theorem cyl_base (x : T.N.X) (t : I) : cyl H (base H x,t) = T.cyl (x,σ t) := by
  change cyl H (split H (.inl x),t) = _
  simp [cyl]

theorem cyl_insert (i : Fin m) (w : Wall q 0) (t : I) :
    cyl H (H.insert i w,t) = outer T i (w,t) := by
  change cyl H (split H (.inr (i,w)),t) = _
  simp [cyl]

theorem cyl_zero (y : H.M.X) : cyl H (y,0) = H.upper y := by
  rcases casesUpper H y with ⟨x,rfl⟩|⟨i,w,rfl⟩
  · rw [cyl_base,symm_zero]
    exact (H.oldEnd ⟨x,old x⟩).symm
  rw [cyl_insert,H.newEnd]
  unfold outer
  congr 2
  exact Prod.ext (Subtype.ext (by simp [outerDisk,wall])) rfl

theorem cyl_continuous : Continuous (cyl H) := by
  let a := fun p : T.N.X × I => T.cyl (p.1,σ p.2)
  let b := fun p : (Fin m × Wall q 0) × I => outer T p.1.1 (p.1.2,p.2)
  have ca : Continuous a := T.cylinder.continuous.comp
    (continuous_fst.prodMk (symmHomeomorph.continuous.comp continuous_snd))
  have cb : Continuous b := by
    have co : Continuous (Function.uncurry T.disk) := continuous_prod_of_discrete_left.mpr
      (fun i => (T.disks i).continuous)
    exact co.comp (show Continuous fun p : (Fin m × Wall q 0) × I =>
      (p.1.1,(outerDisk (p.1.2,p.2)).swap) by unfold outerDisk; fun_prop)
  have eq : cyl H = Sum.elim a b ∘ Homeomorph.sumProdDistrib ∘
      ((split H).symm.prodCongr (Homeomorph.refl I)) := by
    funext ⟨y,t⟩
    rcases casesUpper H y with ⟨x,rfl⟩|⟨i,w,rfl⟩
    · rw [cyl_base]
      change T.cyl (x,σ t) = Sum.elim a b (Homeomorph.sumProdDistrib
        ((split H).symm (split H (.inl x)),t))
      rw [Homeomorph.symm_apply_apply]; rfl
    rw [cyl_insert]
    change outer T i (w,t) = Sum.elim a b (Homeomorph.sumProdDistrib
      ((split H).symm (split H (.inr (i,w))),t))
    rw [Homeomorph.symm_apply_apply]; rfl
  rw [eq]
  exact (ca.sumElim cb).comp (Homeomorph.continuous _ |>.comp (Homeomorph.continuous _))

theorem apart (i : Fin m) (p z) : T.cyl p ≠ T.disk i z := by
  intro h
  obtain ⟨w,_⟩ := (T.glue i _ _).mp h
  exact noSphere w.1

theorem disk_index {i j : Fin m} {p z} (h : T.disk i p = T.disk j z) : i = j := by
  by_contra ne
  exact disjoint_left.mp (T.separate ne) ⟨p,rfl⟩ ⟨z,h.symm⟩

theorem cyl_embedding [T2Space X] : IsEmbedding (cyl H) := by
  letI := H.compact
  apply ((cyl_continuous H).isClosedEmbedding _).isEmbedding
  rintro ⟨y,t⟩ ⟨z,s⟩ h
  rcases casesUpper H y with ⟨x,rfl⟩|⟨i,w,rfl⟩ <;>
    rcases casesUpper H z with ⟨x',rfl⟩|⟨j,v,rfl⟩ <;>
    simp only [cyl_base,cyl_insert,outer] at h
  · obtain ⟨rfl,ht⟩ := Prod.mk.inj (T.cylinder.injective h)
    rw [symmHomeomorph.injective ht]
  · exact (apart j _ _ h).elim
  · exact (apart i _ _ h.symm).elim
  · obtain rfl := disk_index h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outer_inj (Prod.swap_injective ((T.disks i).injective h)))
    rfl

theorem cyl_glue (i : Fin m) (p : H.M.X × I) (z : Handle q 0) :
    cyl H p = cap T i z ↔ ∃ w, p = (H.insert i w,1) ∧ wall w = z := by
  rcases p with ⟨y,t⟩
  constructor
  · intro h
    rcases casesUpper H y with ⟨x,rfl⟩|⟨j,w,rfl⟩
    · rw [cyl_base] at h
      exact (apart i _ _ h).elim
    rw [cyl_insert] at h
    obtain rfl := disk_index (show T.disk j _ = T.disk i _ from h)
    obtain ⟨ht,hw⟩ := (halves_meet (w,t) z).mp
      (Prod.swap_injective ((T.disks j).injective h))
    exact ⟨w,Prod.ext rfl ht,hw⟩
  · rintro ⟨w,e,rfl⟩
    rw [e,cyl_insert,outer,cap,(halves_meet (w,1) _).mpr ⟨rfl,rfl⟩]

theorem cyl_side (p : H.M.X × I) : cyl H p ∈ S ↔ p.1 ∈ boundary H.M.smooth := by
  rcases p with ⟨y,t⟩
  rw [← H.side]
  change cyl H (y,t) ∈ S ↔ H.upper y ∈ S
  rw [← cyl_zero]
  rcases casesUpper H y with ⟨x,rfl⟩|⟨i,w,rfl⟩
  · rw [cyl_base,cyl_base,T.fixed,T.fixed]
  rw [cyl_insert,cyl_insert]
  exact iff_of_false (disjoint_left.mp (T.away i) ⟨_,rfl⟩)
    (disjoint_left.mp (T.away i) ⟨_,rfl⟩)

theorem cyl_local [T2Space X] {Y : Type} [TopologicalSpace Y] (P : Plots Y)
    (j : Y → H.M.X) (op : IsOpenEmbedding j)
    (sm : ∀ y, matchesAt P (charts H.M.smooth) j y)
    (hm : ∀ z, matchesAt (pair P (ambient Subtype.val)) (tests A)
      (fun p => cyl H (j p.1,p.2)) z)
    (u : Y) (t : I) :
    matchesAt (pair (charts H.M.smooth) (ambient Subtype.val)) (tests A) (cyl H) (j u,t) := by
  intro n s f x hx
  haveI : Nonempty Y := ⟨u⟩
  let g : s → Y := Function.invFun j ∘ Prod.fst ∘ f
  let v := Prod.snd ∘ f
  have tr (c : ContinuousAt (Prod.fst ∘ f) x) :
      (j ∘ g) =ᶠ[𝓝 x] (Prod.fst ∘ f) := by
    haveI : Nonempty Y := ⟨u⟩
    filter_upwards [c.preimage_mem_nhds (op.isOpen_range.mem_nhds
      (show (Prod.fst ∘ f) x ∈ range j from ⟨u,by simp [hx]⟩))] with z hz
    exact Function.invFun_eq hz
  have aux (c : ContinuousAt (Prod.fst ∘ f) x) :
      pair (charts H.M.smooth) (ambient Subtype.val) s f x ↔ tests A s (cyl H ∘ f) x := by
    have e := tr c
    have e' : (fun z => cyl H (j (g z),v z)) =ᶠ[𝓝 x] cyl H ∘ f := by
      filter_upwards [e] with z hz
      exact congrArg (cyl H) (Prod.ext hz rfl : (j (g z),v z) = f z)
    have a : P s g x ↔ charts H.M.smooth s (Prod.fst ∘ f) x := by
      refine (sm _ n s g x rfl).trans ?_
      simp only [charts]
      rw [e.eq_of_nhds]
      refine and_congr (continuousAt_congr e) ?_
      exact forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
        exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun _ => and_congr_right fun _ => (e.fun_comp (fun z => (b z).val)).congr_right
    refine (and_congr a.symm Iff.rfl).trans ((hm _ n s (fun z => (g z,v z)) x rfl).trans ?_)
    change tests A s (fun z => cyl H (j (g z),v z)) x ↔ _
    simp only [tests]
    rw [e'.eq_of_nhds]
    refine and_congr (continuousAt_congr e') ?_
    exact forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => (e'.fun_comp b.coord).congr_right
  exact ⟨fun hf => (aux hf.1.1).mp hf,fun hf =>
    (aux ((cyl_embedding H).continuousAt_iff.mpr hf.1).fst).mpr hf⟩

theorem cyl_product [T2Space X] (p : H.M.X × I) (h : p.1 ∉ ⋃ i, range (H.insert i)) :
    matchesAt (pair (charts H.M.smooth) (ambient Subtype.val)) (tests A) (cyl H) p := by
  rcases p with ⟨y,t⟩
  rcases casesUpper H y with ⟨u,rfl⟩|⟨i,w,rfl⟩
  case inr => exact (h (mem_iUnion.mpr ⟨i,w,rfl⟩)).elim
  apply cyl_local H (charts T.N.smooth) (base H) ((split H).isOpenEmbedding.comp .inl)
  · intro y n s f x _
    exact H.keepSmooth _ n s (fun z => ⟨f z,old _⟩) x rfl
  · intro p n s f x _
    let v := Prod.snd ∘ f
    have b : ambient Subtype.val s v x ↔ ambient Subtype.val s (σ ∘ v) x :=
      ⟨ProductRegion.symm_plot,fun hv => by simpa [Function.comp_def] using ProductRegion.symm_plot hv⟩
    simp only [cyl_base]
    exact (and_congr Iff.rfl b).trans (T.product _ (by
      intro bad
      obtain ⟨_,w,_⟩ := mem_iUnion.mp bad
      exact noSphere w.1) n s (fun z => ((f z).1,σ (v z))) x rfl)

variable [T2Space X]

def reverse : Trace A S q 0 m where
  N := H.M
  compact := H.compact
  cyl := cyl H
  cylinder := cyl_embedding H
  foot := H.insert
  framed i := ⟨H.inserted i,H.insertSmooth i⟩
  apart := H.apart
  interiorFeet := H.interior_insert
  disk := cap T
  disks i := (T.disks i).comp ((Homeomorph.prodComm _ _).isEmbedding.comp
    ((show Continuous (@innerDisk q 0) by unfold innerDisk; fun_prop).isClosedEmbedding
      inner_inj).isEmbedding)
  separate i j h := (T.separate h).mono (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
    (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
  glue := cyl_glue H
  fixed := cyl_side H
  away i := (T.away i).mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
  product := cyl_product H
  bottom x := by
    rw [show (fun y => cyl H (y,0)) = H.upper from funext (cyl_zero H)]
    exact H.smooth x

theorem low : (reverse H).low = T.high := by
  change range (fun y => cyl H (y,0)) = _
  rw [show (fun y => cyl H (y,0)) = H.upper from funext (cyl_zero H),H.image]

theorem high : (reverse H).high = T.low := by
  ext x
  constructor
  · rintro (⟨⟨y,t⟩,⟨ht,hy⟩,rfl⟩|hd)
    · change t = 1 at ht
      subst t
      rcases casesUpper H y with ⟨u,rfl⟩|⟨i,w,rfl⟩
      · exact ⟨u,by change T.cyl (u,0) = cyl H (base H u,1); rw [cyl_base,symm_one]⟩
      exact (hy (mem_iUnion.mpr ⟨i,w,by
        change ‖w.2.val‖ < 1
        rw [Subsingleton.elim w.2.val 0,norm_zero]; exact zero_lt_one,rfl⟩)).elim
    obtain ⟨i,p,hp,_⟩ := mem_iUnion.mp hd
    exact (noSphere ⟨p.2.val,hp⟩).elim
  · rintro ⟨u,rfl⟩
    refine Or.inl ⟨(base H u,1),⟨rfl,?_⟩,?_⟩
    · intro bad
      obtain ⟨i,w,_,hw⟩ := mem_iUnion.mp bad
      obtain ⟨z,_⟩ := (H.meet ⟨u,old u⟩ i w).mp hw.symm
      exact noSphere z.1
    change cyl H (base H u,1) = T.cyl (u,0)
    rw [cyl_base,symm_one]

theorem region : (reverse H).region = T.region := by
  ext x
  constructor
  · rintro (⟨⟨y,t⟩,rfl⟩|hd)
    · change cyl H (y,t) ∈ T.region
      rcases casesUpper H y with ⟨u,rfl⟩|⟨i,w,rfl⟩
      · rw [cyl_base]; exact Or.inl ⟨_,rfl⟩
      rw [cyl_insert]
      exact Or.inr (mem_iUnion.mpr ⟨i,_,rfl⟩)
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hd
    exact Or.inr (mem_iUnion.mpr ⟨i,_,rfl⟩)
  · rintro (⟨⟨u,t⟩,rfl⟩|hd)
    · exact Or.inl ⟨(base H u,σ t),by
        change cyl H (base H u,σ t) = _
        rw [cyl_base,symm_symm]⟩
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hd
    obtain ⟨p,hp⟩ := halves_surjective z.swap
    have e := congrArg Prod.swap hp
    rw [Prod.swap_swap] at e
    rw [← e]
    cases p with
    | inl p => exact Or.inr (mem_iUnion.mpr ⟨i,p,rfl⟩)
    | inr p => exact Or.inl ⟨(H.insert i p.1,p.2),cyl_insert H i p.1 p.2⟩

theorem stretched (i : Fin m) :
    (reverse H).Stretched i (fun z => T.disk i z.swap) := by
  refine ⟨(T.disks i).comp (Homeomorph.prodComm _ _).isEmbedding,?_,?_,?_⟩
  · intro x y z h
    change T.disk i (x,z).swap = T.disk i (innerDisk (y,z)).swap
    have e : x = (innerDisk (y,z)).1 := Subtype.ext (by
      change x.val = (1/2:ℝ) • y.val
      rw [h,smul_smul]; norm_num)
    exact congrArg (T.disk i) (congrArg Prod.swap (Prod.ext e rfl))
  · intro x w t h
    change _ = cyl H (H.insert i w,t)
    rw [cyl_insert,outer]
    exact congrArg (T.disk i) (congrArg Prod.swap (Prod.ext (Subtype.ext h) rfl))
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨p,rfl⟩ := halves_surjective z
      cases p with
      | inl u => exact .inr ⟨u,rfl⟩
      | inr u => exact .inl ⟨(H.insert i u.1,u.2),⟨u.1,rfl⟩,cyl_insert H i u.1 u.2⟩
    · rintro (⟨⟨y,t⟩,⟨w,hw⟩,rfl⟩|⟨z,rfl⟩)
      · change H.insert i w = y at hw
        subst y
        exact ⟨outerDisk (w,t),(cyl_insert H i w t).symm⟩
      exact ⟨innerDisk z,rfl⟩

theorem faces : FacesReversed T (reverse H) := by
  apply faces_of_axes H _ (region H) (low H) (high H)
  · intro i w
    exact (cyl_zero H _).trans (H.newEnd i w)
  · intro i w
    exact (noSphere w.1).elim
  · intro x y h
    have e : y.val = base H x.val :=
      H.emb.injective (((cyl_zero H y.val).symm.trans h.symm).trans (H.oldEnd x).symm)
    change cyl H (y.val,1) = _
    rw [e,cyl_base,symm_one]
  · intro i
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      refine Or.inl ⟨z,?_⟩
      change T.disk i _ = T.disk i (innerDisk _).swap
      apply congrArg
      exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by simp [innerDisk,LayerData.axis]))
    · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
      · refine ⟨z,?_⟩
        change T.disk i (innerDisk _).swap = T.disk i _
        apply congrArg
        exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by simp [innerDisk,LayerData.axis]))
      exact (noSphere p.1).elim
  · intro i
    exact stretched_core (stretched H i)

theorem reversal (h : Rounded (reverse H)) (V : Set X)
    (hd : ∀ i, Disjoint V (range (T.disk i))) : Reversal V T (reverse H) :=
  ⟨low H,high H,region H,h,⟨_,HEq.rfl,faces H⟩,
    fun x _ => ⟨base H x,cyl_base H x⟩,
    fun i => (hd i).mono_right (by rintro _ ⟨z,rfl⟩; exact ⟨_,rfl⟩)⟩

theorem kept : range (base H) = (reverse H).keptSet := by
  rw [← show range H.keep = (reverse H).keptSet from H.reverse_kept]
  exact Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
    (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩)

def oldEquiv : T.N.X ≃ₜ ↥(reverse H).keptSet :=
  let emb : IsEmbedding (base H) := (split H).isEmbedding.comp .inl
  emb.toHomeomorph.trans (Homeomorph.setCongr (kept H))

theorem oldEquiv_val (y : ↥(reverse H).keptSet) :
    base H ((oldEquiv H).symm y) = y.val :=
  congrArg Subtype.val ((oldEquiv H).apply_symm_apply y)

private theorem emptyProduct {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [IsEmpty Y]
    {P : Plots Y} {Q : Plots Z} (f : Y → Z) : openProduct P Q f :=
  ⟨.of_isEmpty f, fun y => isEmptyElim y⟩

def replacement : (reverse H).Replacement where
  M := T.N
  compact := T.compact
  upper x := T.cyl (x,0)
  emb := T.cylinder.comp (isEmbedding_graph continuous_const)
  image := (high H).symm
  smooth := T.bottom
  side := Set.ext fun x => T.fixed (x,0)
  keep := (oldEquiv H).symm
  insert _ w := (noSphere w.1).elim
  kept := (oldEquiv H).symm.isEmbedding
  inserted i := by
    haveI : IsEmpty (Wall 0 q) := ⟨fun w => noSphere w.1⟩
    exact .of_subsingleton _
  apart i j _ := disjoint_left.mpr (by rintro _ ⟨w,_⟩; exact (noSphere w.1).elim)
  keepSmooth y n s f x _ := by
    let g := (oldEquiv H).symm ∘ f
    have e : base H ∘ g = Subtype.val ∘ f := funext fun z => oldEquiv_val H (f z)
    have h := H.keepSmooth _ n s (fun z => ⟨g z,old _⟩) x rfl
    change charts T.N.smooth s g x ↔ charts H.M.smooth s (base H ∘ g) x at h
    rw [e] at h
    exact h.symm
  insertSmooth _ w := (noSphere w.1).elim
  meet _ _ w := (noSphere w.1).elim
  quotientMap := by
    haveI : IsEmpty (Wall 0 q) := ⟨fun w => noSphere w.1⟩
    apply IsQuotientMap.of_comp (continuous_inl.comp (oldEquiv H).continuous)
      ((oldEquiv H).symm.continuous.sumElim continuous_of_discreteTopology)
    convert IsQuotientMap.id (X := T.N.X) using 1
    exact funext fun x => (oldEquiv H).symm_apply_apply x
  oldEnd y := by
    change T.cyl (_,0) = cyl H (y.val,1)
    rw [← oldEquiv_val H y,cyl_base,symm_one]
  newEnd _ w := (noSphere w.1).elim
  width := H.width
  pos := H.pos
  seam _ p := (noSphere p.1.2).elim
  product _ := by
    haveI : IsEmpty (Rim q 0) := ⟨fun w => noSphere w.2⟩
    exact emptyProduct _
  center _ p := (noSphere p.1.2).elim
  sides _ p := (noSphere p.1.2).elim

def emptyRimModel {u v : ℕ} {P : Trace A S u v m} {Q : Trace A S v u m}
    [IsEmpty (Rim v u)] (C : AttachmentCharts P) (D : Q.Replacement)
    (hw : D.width = C.H.width) (i : Fin m) : Q.RimChart D i := by
  let R := C.rimChart i
  exact {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    domain := R.domain
    half := R.half
    openHalf := R.openHalf
    change := R.change
    chart := isEmptyElim
    emb := .of_subsingleton _
    product := fun p => isEmptyElim p
    neighborhood := fun p => isEmptyElim p
    edge := fun p => isEmptyElim p
    collar := by rw [hw]; exact R.collar
    signed := fun z => isEmptyElim z
    left := isEmptyElim
    right := isEmptyElim
    leftProduct := emptyProduct _
    rightProduct := emptyProduct _
    leftFace := fun p => isEmptyElim p
    rightWall := fun p => isEmptyElim p
    rightFree := fun p => isEmptyElim p
    center := fun p => isEmptyElim p
    oldChart := fun p => isEmptyElim p
    blockChart := fun p => isEmptyElim p }

def rimModel (C : AttachmentCharts T) (i : Fin m) :
    (reverse C.H).RimChart (replacement C.H) i := by
  haveI : IsEmpty (Rim q 0) := ⟨fun w => noSphere w.2⟩
  exact emptyRimModel C (replacement C.H) rfl i

theorem no_zone (C : AttachmentCharts T) (i : Fin m) :
    (rimModel C i).zone = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨p,_⟩
  exact noSphere p.1.2

open scoped ContDiff
open SmoothManifolds.ModelData

lemma radial_test {Y : Type} (w : Y → Wall q 0) (t : Y → ℝ) (a b : ℝ)
    (hb : b ≠ 0) (hp : ∀ p, 0 < a+b*t p)
    {n} (s : Set (Euclidean n)) (f : s → Y) (x : s) :
    ambient (fun p => ((w p).1.val,(w p).2.val,t p)) s f x ↔
      ambient (fun p => ((w p).2.val,(a+b*t p) • (w p).1.val)) s f x := by
  let r := fun z : V q × V 0 × ℝ => (z.2.1,(a+b*z.2.2) • z.1)
  let l := fun z : V 0 × V q => (‖z.2‖⁻¹ • z.2,z.1,(‖z.2‖-a)/b)
  let j := fun p => ((w p).2.val,(a+b*t p) • (w p).1.val)
  have hn (p) : ‖(j p).2‖ = a+b*t p := by
    simp only [j,norm_smul,Real.norm_of_nonneg (hp p).le,(w p).1.property,mul_one]
  have he : l ∘ j = fun p => ((w p).1.val,(w p).2.val,t p) := by
    funext p
    unfold Function.comp l
    rw [hn]
    simp only [j,inv_smul_smul₀ (hp p).ne']
    congr 2
    field_simp
    <;> ring
  constructor
  · intro h
    have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hr.contDiffOn
  · intro h
    have hd : ContDiffOn ℝ ∞ l {z | z.2 ≠ 0} := by
      intro z hz
      have ht : ContDiffAt ℝ ∞ (@Prod.snd (V 0) (V q)) z := contDiffAt_snd
      have hn := ht.norm ℝ hz
      exact (((hn.inv (norm_ne_zero_iff.mpr hz)).smul ht).prodMk
        (contDiffAt_fst.prodMk ((hn.sub contDiffAt_const).div_const b))).contDiffWithinAt
    have hx : (j (f x)).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact (hp _).ne')
    rw [← he]
    exact Surgery.Radial.ambient_comp (i := j) h (isOpen_ne_fun continuous_snd continuous_const) hx hd

theorem disk_smooth (C : AttachmentCharts T) (i : Fin m) (p) :
    matchesAt (handlePlots 0 q) (tests A) (T.disk i) p := by
  apply C.added
  · rintro ⟨z,_⟩
    exact noSphere z.1.1
  · rintro ⟨w,_⟩
    exact noSphere w.1

theorem cap_smooth (C : AttachmentCharts T) (i : Fin m) (p) :
    matchesAt (handlePlots q 0) (tests A) (cap T i) p := by
  intro n s f x _
  refine Iff.trans ?_ (disk_smooth C i _ n s (fun z => (innerDisk (f z)).swap) x rfl)
  let r := fun z : V q × V 0 => (z.2,(1/2:ℝ) • z.1)
  let l := fun z : V 0 × V q => ((2:ℝ) • z.2,z.1)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hr.contDiffOn
  · intro h
    have k := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hl.contDiffOn
    obtain ⟨U,o,mem,g,hg,e⟩ := k
    exact ⟨U,o,mem,g,hg,e.trans (Eventually.of_forall fun y => by
      simp [l,Function.comp_def,innerDisk,smul_smul])⟩

lemma triple {Y : Type} (w : Y → Wall q 0) (t : Y → ℝ)
    {n} (s : Set (Euclidean n)) (f : s → Y) (x : s) :
    ambient (fun p => ((w p).1.val,(w p).2.val,t p)) s f x ↔
      wallPlots q 0 s (w ∘ f) x ∧ ambient t s f x := by
  constructor
  · rintro ⟨U,o,m,g,h,e⟩
    exact ⟨⟨U,o,m,fun z => ((g z).1,(g z).2.1),h.fst.prodMk h.snd.fst,
      e.mono fun y hy => congrArg (fun p => (p.1,p.2.1)) hy⟩,
      U,o,m,fun z => (g z).2.2,h.snd.snd,e.mono fun y hy => congrArg (fun p => p.2.2) hy⟩
  · rintro ⟨⟨U,o,m,g,h,e⟩,V,p,r,l,d,a⟩
    have hg := h.mono (inter_subset_left (s := U) (t := V))
    refine ⟨U ∩ V,o.inter p,⟨m,r⟩,fun z => ((g z).1,(g z).2,l z),
      hg.fst.prodMk (hg.snd.prodMk (d.mono inter_subset_right)),?_⟩
    filter_upwards [e,a] with y hy ay
    change g y.val = ((w (f y)).1.val,(w (f y)).2.val) at hy
    change ((g y.val).1,(g y.val).2,l y.val) = _
    rw [hy]; exact Prod.ext rfl (Prod.ext rfl ay)

theorem outer_smooth (C : AttachmentCharts T) (i : Fin m) (p) :
    matchesAt (pair (wallPlots q 0) (ambient Subtype.val)) (tests A) (outer T i) p := by
  intro n s f x _
  let w := @Prod.fst (Wall q 0) I
  let t := fun p : Wall q 0 × I => p.2.val
  have a := radial_test w t 1 (-1/2) (by norm_num)
    (fun p => by unfold t; linarith [p.2.property.2]) s f x
  have e : (fun p => ((w p).2.val,(1+(-1/2)*t p) • (w p).1.val)) =
      fun p => ((outerDisk p).2.val,(outerDisk p).1.val) := by
    funext p
    exact Prod.ext rfl (congrArg (fun c : ℝ => c • p.1.1.val)
      (by change 1+(-1/2)*p.2.val = 1-p.2.val/2; ring))
  rw [e] at a
  exact (triple w t s f x).symm.trans (a.trans
    (disk_smooth C i _ n s (fun z => (outerDisk (f z)).swap) x rfl))

theorem insert_open (i : Fin m) : IsOpenEmbedding (H.insert i) := by
  have op : IsOpenEmbedding (Prod.mk i : Wall q 0 → Fin m × Wall q 0) := by
    refine ⟨isEmbedding_prodMkRight _,?_⟩
    rw [show range (Prod.mk i : Wall q 0 → Fin m × Wall q 0) = Prod.fst ⁻¹' {i} by
      ext ⟨j,w⟩; simp [eq_comm]]
    exact (isOpen_discrete _).preimage continuous_fst
  exact (split H).isOpenEmbedding.comp (IsOpenEmbedding.inr.comp op)

theorem cyl_smooth (C : AttachmentCharts T) (p) :
    matchesAt (reverse C.H).cylPlots (tests A) (cyl C.H) p := by
  by_cases h : p.1 ∈ ⋃ i, range (C.H.insert i)
  · rcases p with ⟨y,t⟩
    change y ∈ ⋃ i, range (C.H.insert i) at h
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp h
    apply cyl_local C.H (wallPlots q 0) _ (insert_open C.H i) (C.H.insertSmooth i)
    intro z
    simp only [cyl_insert]
    exact outer_smooth C i z
  exact cyl_product C.H p h

theorem rounded (C : AttachmentCharts T)
    (hg : ∀ i w, (reverse C.H).signedWall i w) : Rounded (reverse C.H) := by
  haveI : IsEmpty (Rim q 0) := ⟨fun w => noSphere w.2⟩
  haveI := C.H.M.smooth.topologicalManifold.hausdorff
  have cl (i : Fin m) : closure (range (C.H.insert i)) = range (C.H.insert i) :=
    (isCompact_range (C.H.inserted i).continuous).isClosed.closure_eq
  refine ⟨{
    dim := (Nat.add_comm _ _).trans C.dim
    H := replacement C.H
    rimChart := rimModel C
    original := fun z _ _ => cyl_smooth C z
    added := fun i p _ _ => cap_smooth C i p
    glue := fun i w _ => hg i w
    tube := fun i => range (C.H.insert i)
    room := fun i => ⟨(insert_open C.H i).isOpen_range,Subset.rfl⟩
    collared := fun i => ⟨isEmptyElim,.of_subsingleton _,fun z => isEmptyElim z,
      fun z => isEmptyElim z,fun z => isEmptyElim z,by
        exact Set.Subset.antisymm subset_union_left (union_subset Subset.rfl (by rintro _ ⟨z,_⟩; exact isEmptyElim z))⟩
    apart := fun i j ne => (C.H.apart ne).mono (cl i).subset (cl j).subset
    inside := fun i => (C.H.interior_insert i).mono_left (cl i).subset
    localize := fun i z h => by simp [no_zone] at h
    separate := fun i j _ => by simp [no_zone]
    start := C.finish
    finish := C.start
    bottom := by rw [low,region]; exact C.top
    top := by rw [high,region]; exact C.bottom
    exterior := ?_ }⟩
  obtain ⟨a,ha,hs,hx⟩ := C.exterior
  refine ⟨a,ha,hs,fun y hy t => ?_⟩
  rcases casesUpper C.H y with ⟨x,rfl⟩|⟨i,w,rfl⟩
  case inr => exact (hy (mem_iUnion.mpr ⟨i,w,rfl⟩)).elim
  have out : x ∉ ⋃ i, C.tube i := by
    intro bad
    obtain ⟨i,hi⟩ := mem_iUnion.mp bad
    obtain ⟨f,_,_,_,_,e⟩ := C.collared i
    rw [e] at hi
    rcases hi with ⟨w,_⟩|⟨z,_⟩
    · exact noSphere w.1
    exact noSphere z.1.1
  obtain ⟨⟨y,hy,fy⟩,z,hz,fz⟩ := hx x out t
  change (∃ w : ↥C.finish.base, w.val = cyl C.H (base C.H x,0) ∧
    ∀ u : I, u.val = a*t.val → C.finish.map (w,t) = cyl C.H (base C.H x,u)) ∧
    ∃ w : ↥C.start.base, w.val = cyl C.H (base C.H x,1) ∧
    ∀ u : I, u.val = 1-a*t.val → C.start.map (w,t) = cyl C.H (base C.H x,u)
  simp only [cyl_base,symm_zero,symm_one]
  exact ⟨⟨z,hz,fun u hu => fz _ (by change 1-u.val = _; rw [hu])⟩,
    y,hy,fun u hu => fy _ (by change 1-u.val = _; rw [hu]; ring)⟩

abbrev PatchWall (q : ℕ) := ↥(univ : Set (Wall q 0))

def radial {J : Set ℝ} {a b : ℝ} (h : ∀ t : J, a + b*t.val ∈ Ioc (0:ℝ) 1)
    (p : PatchWall q × J) : Handle q 0 :=
  (⟨(a+b*p.2.val) • p.1.val.1.val,by
    rw [norm_smul,Real.norm_of_nonneg (h p.2).1.le,p.1.val.1.property,mul_one]
    exact (h p.2).2⟩,p.1.val.2)

variable {J : Set ℝ} {a b : ℝ}
theorem radial_norm (h : ∀ t : J, a+b*t.val ∈ Ioc (0:ℝ) 1) (p : PatchWall q × J) :
    ‖(radial h p).1.val‖ = a + b*p.2.val := by
  simp only [radial,norm_smul,Real.norm_of_nonneg (h p.2).1.le,p.1.val.1.property,mul_one]

theorem radial_range (h : ∀ t : J, a+b*t.val ∈ Ioc (0:ℝ) 1) :
    range (radial (q := q) h) =
      {z : Handle q 0 | ∃ t : J, ‖z.1.val‖ = a+b*t.val} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.2,radial_norm h p⟩
  · rintro ⟨t,e⟩
    have hp : 0 < ‖z.1.val‖ := e.symm ▸ (h t).1
    let u : Sphere q := ⟨‖z.1.val‖⁻¹ • z.1.val,by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z.1.val‖⁻¹),inv_mul_cancel₀ hp.ne']⟩
    refine ⟨(⟨(u,z.2),trivial⟩,t),Prod.ext (Subtype.ext ?_) rfl⟩
    change (a+b*t.val) • ‖z.1.val‖⁻¹ • z.1.val = _
    rw [← e,smul_inv_smul₀ hp.ne']

theorem radial_embedding (hb : b ≠ 0) (h : ∀ t : J, a+b*t.val ∈ Ioc (0:ℝ) 1) :
    IsEmbedding (radial (q := q) h) := by
  let G := @radial q J a b h
  let U := range G
  have hp (z : ↥U) : 0 < ‖z.val.1.val‖ := by
    obtain ⟨z,⟨p,rfl⟩⟩ := z
    exact (radial_norm h p).symm ▸ (h p.2).1
  have ht (z : ↥U) : (‖z.val.1.val‖-a)/b ∈ J := by
    obtain ⟨z,⟨p,rfl⟩⟩ := z
    change (‖(radial h p).1.val‖-a)/b ∈ J
    rw [radial_norm,add_sub_cancel_left,mul_div_cancel_left₀ _ hb]
    exact p.2.property
  let inv : ↥U → PatchWall q × J := fun z =>
    (⟨(⟨‖z.val.1.val‖⁻¹ • z.val.1.val,by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp z).le),inv_mul_cancel₀ (hp z).ne']⟩,
      z.val.2),trivial⟩,⟨_,ht z⟩)
  have ci : Continuous inv := by
    have ne (z : ↥U) : ‖z.val.1.val‖ ≠ 0 := (hp z).ne'
    unfold inv
    fun_prop (disch := exact ne _)
  have li : Function.LeftInverse inv (rangeFactorization G) := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      refine Prod.ext (Subtype.ext ?_) rfl
      change ‖(radial h p).1.val‖⁻¹ • (a+b*p.2.val) • p.1.val.1.val = _
      rw [radial_norm,inv_smul_smul₀ (h p.2).1.ne']
    · apply Subtype.ext
      change (‖(radial h p).1.val‖-a)/b = _
      rw [radial_norm,add_sub_cancel_left,mul_div_cancel_left₀ _ hb]
  have co : Continuous G := by unfold G radial; fun_prop
  exact IsEmbedding.subtypeVal.comp (li.isEmbedding ci co.rangeFactorization)

abbrev PosTime := ↥(Ico (0:ℝ) (1/2))
abbrev FullTime := ↥(Ioo (-(1/2):ℝ) (1/2))

theorem innerBounds (t : PosTime) : 1 + (-1:ℝ)*t.val ∈ Ioc (0:ℝ) 1 := by
  constructor <;> linarith [t.property.1,t.property.2]

theorem bandBounds (t : FullTime) : 1/2 + (1/2:ℝ)*t.val ∈ Ioc (0:ℝ) 1 := by
  constructor <;> linarith [t.property.1,t.property.2]

def back (t : PosTime) : I := ⟨1-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem back_open : IsOpenEmbedding back := by
  have co : Continuous back := by unfold back; fun_prop
  have emb := IsEmbedding.of_comp (g := fun t : I => 1-t.val) co
    (by fun_prop) (by
      convert (IsEmbedding.subtypeVal (p := fun t : ℝ => t ∈ Ico (0:ℝ) (1/2))) using 1
      ext t
      simp [back])
  refine ⟨emb,?_⟩
  rw [show range back = {u : I | (1/2:ℝ) < u.val} by
    ext u
    constructor
    · rintro ⟨t,rfl⟩
      change (1/2:ℝ) < 1-t.val
      linarith [t.property.2]
    · intro h
      change (1/2:ℝ) < u.val at h
      exact ⟨⟨1-u.val,by constructor <;> linarith [u.property.2]⟩,
        Subtype.ext (by simp [back])⟩]
  exact isOpen_lt continuous_const continuous_subtype_val

def left (i : Fin m) (p : PatchWall q × PosTime) := (H.insert i p.1.val,back p.2)

def band (T : Trace A S 0 q m) (i : Fin m) (p : PatchWall q × FullTime) :=
  T.disk i (radial bandBounds p).swap

theorem inner_open : IsOpenEmbedding (radial (q := q) innerBounds) := by
  refine ⟨radial_embedding (by norm_num) _,?_⟩
  rw [radial_range]
  have e : {z : Handle q 0 | ∃ t : PosTime, ‖z.1.val‖ = 1 + (-1:ℝ)*t.val} =
      {z | 1/2 < ‖z.1.val‖} := by
    ext z
    constructor
    · rintro ⟨t,h⟩
      change 1/2 < ‖z.1.val‖
      linarith [t.property.2]
    · intro h
      change 1/2 < ‖z.1.val‖ at h
      exact ⟨⟨1-‖z.1.val‖,by constructor <;> linarith [z.1.property]⟩,by dsimp; ring⟩
  rw [e]
  exact isOpen_lt continuous_const (by fun_prop)

theorem band_open (i : Fin m)
    (hi : ∀ z, ‖z.2.val‖ < 1 → T.disk i z ∈ interior (range (T.disk i))) :
    IsOpenEmbedding (band T i) := by
  let f := fun p : PatchWall q × FullTime => (radial bandBounds p).swap
  have emb : IsEmbedding f :=
    (Homeomorph.prodComm _ _).isEmbedding.comp (radial_embedding (by norm_num) _)
  refine ⟨(T.disks i).comp emb,?_⟩
  have e : range f = {z : Handle 0 q | ‖z.2.val‖ ∈ Ioo (1/4:ℝ) (3/4)} := by
    ext z
    have aux : z ∈ range f ↔ z.swap ∈ range (radial bandBounds) :=
      ⟨by rintro ⟨p,rfl⟩; exact ⟨p,rfl⟩,by
        rintro ⟨p,h⟩; exact ⟨p,congrArg Prod.swap h⟩⟩
    rw [aux,radial_range]
    change (∃ t : FullTime, ‖z.2.val‖ = 1/2 + 1/2 * t.val) ↔ ‖z.2.val‖ ∈ Ioo _ _
    constructor
    · rintro ⟨t,h⟩
      constructor <;> linarith [t.property.1,t.property.2]
    · rintro ⟨l,u⟩
      exact ⟨⟨2*‖z.2.val‖-1,by constructor <;> linarith⟩,by dsimp; ring⟩
  have op : IsOpen (range f) := by rw [e]; exact isOpen_Ioo.preimage (by fun_prop)
  obtain ⟨U,ou,hu⟩ := (T.disks i).isInducing.isOpen_iff.mp op
  change IsOpen (range (T.disk i ∘ f))
  rw [range_comp,← hu,image_preimage_eq_range_inter]
  have eq : range (T.disk i) ∩ U = interior (range (T.disk i)) ∩ U := by
    refine Subset.antisymm ?_ (inter_subset_inter interior_subset Subset.rfl)
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    have h : z ∈ T.disk i ⁻¹' U := hz
    rw [hu,e] at h
    exact ⟨hi z (lt_trans h.2 (by norm_num)),hz⟩
  rw [eq]
  exact isOpen_interior.inter ou

theorem signed (C : AttachmentCharts T) (i : Fin m)
    (hi : ∀ z, ‖z.2.val‖ < 1 → T.disk i z ∈ interior (range (T.disk i))) (w : Wall q 0) :
    (reverse C.H).signedWall i w := by
  refine ⟨univ,1/2,isOpen_univ,trivial,by norm_num,?_,band T i,left C.H i,
    radial innerBounds,⟨band_open i hi,?_⟩,⟨?_,?_⟩,⟨inner_open,?_⟩,?_,?_⟩
  · intro u _
    change ‖u.2.val‖ < 1
    rw [Subsingleton.elim u.2.val 0,norm_zero]; exact zero_lt_one
  · intro z n s f x _
    exact (radial_test (fun p : PatchWall q × FullTime => p.1.val) (fun p => p.2.val)
      (1/2) (1/2) (by norm_num) (fun p => (bandBounds p.2).1) s f x).trans
      (disk_smooth C i _ n s (fun y => (radial bandBounds (f y)).swap) x rfl)
  · have e : IsOpenEmbedding (Subtype.val : PatchWall q → Wall q 0) :=
      isOpen_univ.isOpenEmbedding_subtypeVal
    exact ((insert_open C.H i).comp e).prodMap back_open
  · intro z n s f x _
    let u := fun p : PatchWall q × PosTime => p.1.val
    let v := fun p : PatchWall q × PosTime => p.2.val
    refine (triple u v s f x).trans (and_congr (C.H.insertSmooth i _ n s (u ∘ f) x rfl) ?_)
    let l := fun t : ℝ => 1-t
    have dl : ContDiff ℝ ∞ l := by unfold l; fun_prop
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dl.contDiffOn
    · intro h
      obtain ⟨U,o,m,g,hg,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dl.contDiffOn
      exact ⟨U,o,m,g,hg,e.trans (Eventually.of_forall fun y => by
        change 1 - (1-(f y).2.val) = (f y).2.val; ring)⟩
  · intro z n s f x _
    refine (radial_test (fun p : PatchWall q × PosTime => p.1.val) (fun p => p.2.val)
      1 (-1) (by norm_num) (fun p => (innerBounds p.2).1) s f x).trans ?_
    have ds : ContDiff ℝ ∞ (@Prod.swap (V 0) (V q)) := contDiff_snd.prodMk contDiff_fst
    have dt : ContDiff ℝ ∞ (@Prod.swap (V q) (V 0)) := contDiff_snd.prodMk contDiff_fst
    exact ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ds.contDiffOn,
      fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dt.contDiffOn⟩
  · intro p hp
    refine ⟨Prod.ext rfl (Subtype.ext ?_),Prod.ext (Subtype.ext ?_) rfl⟩
    · simp [left,back,hp]
    simp [radial,wall,hp]
  · intro p t ht
    constructor
    · change _ = cyl C.H (C.H.insert i p.1.val,back p.2)
      rw [cyl_insert,outer,band]
      apply congrArg
      apply congrArg Prod.swap
      refine Prod.ext (Subtype.ext ?_) rfl
      change (1/2 + 1/2*t.val) • p.1.val.1.val = (1-(1-p.2.val)/2) • p.1.val.1.val
      rw [ht]; congr 1; ring
    · intro u hu
      change _ = cap T i (radial innerBounds p)
      rw [cap,band]
      apply congrArg
      apply congrArg Prod.swap
      refine Prod.ext (Subtype.ext ?_) rfl
      change (1/2 + 1/2*u.val) • p.1.val.1.val =
        (1/2:ℝ) • (1+(-1:ℝ)*p.2.val) • p.1.val.1.val
      rw [smul_smul,ht,hu]; congr 1; ring

theorem reflected (C : AttachmentCharts T)
    (hi : ∀ i z, ‖z.2.val‖ < 1 → T.disk i z ∈ interior (range (T.disk i))) : T.Reflected := by
  intro V _ hd _
  exact ⟨_,reversal C.H (rounded C (fun i => signed C i (hi i))) V hd⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Birth

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

theorem Trace.closedRegion (T : Trace A S k q m) : IsClosed T.region := by
  letI := T.compact
  exact (isCompact_range T.cylinder.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (T.disks i).continuous).isClosed)

namespace Schedule
variable (D : Schedule A L U S c)

theorem closedStrip (R : ProductRegion X) (h : R = D.initial ∨ R ∈ range D.after) :
    IsClosed (range R.map) := by
  letI := isCompact_iff_compactSpace.mp (D.regular R h).2.1
  exact (isCompact_range R.emb.continuous).isClosed

theorem closedPast (n : ℕ) (hn : n ≤ d+2) : IsClosed (D.past n) := by
  induction n with
  | zero =>
    rw [D.begin_eq]
    exact D.closedStrip _ (.inl rfl)
  | succ n ih =>
    let i : Fin (d+2) := ⟨n,hn⟩
    change IsClosed (D.past (i.val+1))
    rw [D.step]
    exact ((ih (by omega)).union (D.trace i).closedRegion).union
      (D.closedStrip _ (.inr ⟨i,rfl⟩))

theorem closedFuture (n : ℕ) (hn : n ≤ d+2) : IsClosed (D.future n) := by
  induction n with
  | zero =>
    rw [D.future_first]
    exact D.closedStrip _ (.inr ⟨_,rfl⟩)
  | succ n ih =>
    let i : Fin (d+2) := ⟨n,hn⟩
    change IsClosed (D.future (i.val+1))
    rw [D.future_step]
    refine ((ih (by omega)).union (D.trace i.rev).closedRegion).union (D.closedStrip _ ?_)
    generalize i.rev = j
    cases j using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨_,(D.before_succ j).symm⟩

theorem region_interior (i : Fin (d+2)) {x : X} (hx : x ∈ (D.trace i).region)
    (hl : x ∉ (D.trace i).low) (hu : x ∉ (D.trace i).high) :
    x ∈ interior (D.trace i).region := by
  have f := D.future_meet i.rev
  rw [Fin.rev_rev] at f
  have hp : x ∉ D.past i.val := fun h => hl ((D.meet i).subset ⟨h,hx⟩)
  have hf : x ∉ D.future i.rev.val := fun h => hu (f.subset ⟨h,hx⟩)
  have ho := ((D.closedPast _ i.isLt.le).union (D.closedFuture _ i.rev.isLt.le)).isOpen_compl
  refine interior_maximal ?_ ho (show x ∉ _ ∪ _ from fun h => h.elim hp hf)
  intro y hy
  by_contra h
  apply hy
  right
  rw [D.future_at,Fin.rev_rev]
  exact Or.inl (fun hh => hh.elim (fun hp' => hy (.inl hp')) h)

end Schedule

theorem Trace.disk_interior (T : Trace A S k q m)
    (hi : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
    (i : Fin m) (z : Handle k q) (hz : z ∉ range wall) (hf : ‖z.2.val‖ < 1) :
    T.disk i z ∈ interior (range (T.disk i)) := by
  letI := T.compact
  have no : T.disk i z ∉ range T.cyl := by
    rintro ⟨p,h⟩
    obtain ⟨w,_,hw⟩ := (T.glue i p z).mp h
    exact hz ⟨w,hw⟩
  have idx (j : Fin m) (h : T.disk i z ∈ range (T.disk j)) : j = i := by
    by_contra ne
    exact disjoint_left.mp (T.separate ne) h ⟨_,rfl⟩
  have ht : T.disk i z ∉ T.high := by
    rintro (⟨p,_,hp⟩|h)
    · exact no ⟨p,hp⟩
    obtain ⟨j,w,hw,e⟩ := mem_iUnion.mp h
    obtain rfl := idx j ⟨w,e⟩
    obtain rfl := (T.disks j).injective e
    exact hf.ne hw
  have h := hi _ (Or.inr (mem_iUnion.mpr ⟨i,z,rfl⟩))
    (by rintro ⟨x,hx⟩; exact no ⟨(x,0),hx⟩) ht
  let B := range T.cyl ∪ ⋃ j : {j : Fin m // j ≠ i}, range (T.disk j.val)
  have cl : IsClosed B := (isCompact_range T.cylinder.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (T.disks j.val).continuous).isClosed)
  have nb : T.disk i z ∉ B := by
    rintro (bad|bad)
    · exact no bad
    obtain ⟨j,hj⟩ := mem_iUnion.mp bad
    exact j.property (idx _ hj)
  refine interior_maximal ?_ (isOpen_interior.inter cl.isOpen_compl) ⟨h,nb⟩
  rintro y ⟨hy,hn⟩
  rcases interior_subset hy with hc|hd
  · exact (hn (.inl hc)).elim
  obtain ⟨j,hj⟩ := mem_iUnion.mp hd
  by_cases e : j = i
  · exact e ▸ hj
  exact (hn (.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩))).elim

theorem Schedule.reflect_zero (D : Schedule A L U S c) (hs : SmoothSchedule D) :
    (D.trace 0).Reflected := by
  obtain ⟨C⟩ := hs.2.1 0
  apply Trace.Birth.reflected C
  intro i z hz
  exact (D.trace 0).disk_interior (fun _ => D.region_interior 0) i z
    (by rintro ⟨w,_⟩; exact Trace.Birth.noSphere w.1) hz

end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

theorem Sided.reflect_positive {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (hp : SmoothSided p)
    (pos : ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → (p.trace i).Reflected) :
    ∃ r : Sided W U L S (dual d c), SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t) := by
  letI := W.hausdorff
  apply p.reflect hp
  intro i
  rcases Nat.eq_zero_or_pos i.val with h|h
  · obtain rfl := (Fin.ext h : i = 0)
    exact p.toSchedule.reflect_zero hp.1
  rcases Nat.eq_zero_or_pos (c i.val) with e|e
  · have aux {n} (e : n = 0) (T : Trace (cornerAtlas W) S i.val (d+1-i.val) n)
        (h : Rounded T) : T.Reflected := by
      subst n
      exact T.vacant_reflected h
    exact aux e _ (hp.1.2.1 i)
  exact pos i h e

theorem Sided.reflect_births {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (hp : SmoothSided p) (hc : ∀ i : Fin (d+2), 0 < i.val → c i.val = 0) :
    ∃ r : Sided W U L S (dual d c), SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t) :=
  p.reflect_positive hp fun i h e => (e.ne' (hc i h)).elim

end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace
open JointTopology HandleData Set Topology Filter SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X}

open JointTopology.RelativeTrace
open private handleCont handleLocal Half halfPlots positive negative negativePlot from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

lemma throughPatch {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {P : Plots Y} {Q : Plots Z} {j : Y → Z} {i : Z → X}
    (hj : IsEmbedding j) (hm : ∀ y, matchesAt P Q j y) (hi : IsEmbedding i)
    (loc : ∀ n (s : Set (Euclidean n)) (f g : s → Z) (x : s), f =ᶠ[𝓝 x] g →
      (Q s f x ↔ Q s g x))
    (cont : ∀ n (s : Set (Euclidean n)) (f : s → Z) (x : s), Q s f x → ContinuousAt f x)
    (p : Y) (ho : range j ∈ 𝓝 (j p)) (h : matchesAt P (tests A) (i ∘ j) p) :
    matchesAt Q (tests A) i (j p) := by
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · haveI : Nonempty Y := ⟨p⟩
    let l := Function.invFun j ∘ f
    have hl : l x = p := by
      unfold l
      rw [Function.comp_apply,hx,Function.leftInverse_invFun hj.injective p]
    have eq : j ∘ l =ᶠ[𝓝 x] f := by
      filter_upwards [hc.preimage_mem_nhds (show range j ∈ 𝓝 (f x) by rw [hx]; exact ho)] with y hy
      exact Function.invFun_eq hy
    refine (loc _ _ _ _ _ eq).symm.trans (((hm p n s l x hl).symm.trans
      (h n s l x hl)).trans ?_)
    have e : (i ∘ j) ∘ l =ᶠ[𝓝 x] i ∘ f := eq.fun_comp i
    simp only [tests]
    rw [e.eq_of_nhds]
    refine and_congr (continuousAt_congr e) ?_
    exact forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => (e.fun_comp b.coord).congr_right
  exact iff_of_false (fun a => hc (cont n s f x a)) (fun a => hc (hi.continuousAt_iff.mpr a.1))

variable {T : Trace A S k q m}

theorem wall_smooth {i : Fin m} {z : Wall k q} (hz : T.signedWall i z) :
    matchesAt T.cylPlots (tests A) T.cyl (T.foot i z,1) ∧
      matchesAt (handlePlots k q) (tests A) (T.disk i) (wall z) := by
  obtain ⟨U,r,_,hu,hr,_,j,l,h,hj,hl,hh,h0,hj'⟩ := hz
  let p : Half U r := (⟨z,hu⟩,⟨0,le_rfl,hr⟩)
  have el : T.cyl ∘ l = j ∘ positive := funext fun w =>
    (hj' w (positive w).2 rfl).1.symm
  have eh : T.disk i ∘ h = j ∘ negative := funext fun w =>
    ((hj' w (positive w).2 rfl).2 (negative w).2 rfl).symm
  constructor
  · change matchesAt _ _ _ (T.foot i p.1.val,1)
    rw [← (h0 p rfl).1]
    apply throughPatch hl.1.isEmbedding hl.2 T.cylinder _ _ p (hl.1.isOpen_range.mem_nhds (mem_range_self p))
    · rw [el]
      intro n s f x hx
      exact hj.2 _ n s (positive ∘ f) x (congrArg positive hx)
    · intro n s f g x e
      have a := e.fun_comp Prod.fst
      have b := e.fun_comp Prod.snd
      refine and_congr ?_ ?_
      · simp only [charts]
        rw [a.eq_of_nhds]
        refine and_congr (continuousAt_congr a) ?_
        exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun _ =>
          exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            exists_congr fun _ => and_congr_right fun _ => (a.fun_comp (fun z => (c z).val)).congr_right
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => (b.fun_comp Subtype.val).congr_right
    · rintro n s f x ⟨hc,U,o,m,g,hg,e⟩
      have ct := (hg.continuousOn.continuousAt (o.mem_nhds m)).comp
        (continuous_subtype_val.continuousAt (x := x))
      exact hc.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr (ct.congr e))
  · change matchesAt _ _ _ (wall p.1.val)
    rw [← (h0 p rfl).2]
    apply throughPatch hh.1.isEmbedding hh.2 (T.disks i) handleLocal handleCont p (hh.1.isOpen_range.mem_nhds (mem_range_self p))
    rw [eh]
    intro n s f x hx
    exact (negativePlot p n s f x hx).trans
      (hj.2 _ n s (negative ∘ f) x (congrArg negative hx))

theorem smooth_off_rim (C : AttachmentCharts T) :
    (∀ p, T.cyl p ∉ ⋃ i, (C.rimChart i).zone → matchesAt T.cylPlots (tests A) T.cyl p) ∧
    ∀ i p, T.disk i p ∉ (C.rimChart i).zone →
      matchesAt (handlePlots k q) (tests A) (T.disk i) p := by
  constructor
  · intro p hp
    by_cases h : ∃ i w, p = (T.foot i w,1)
    · obtain ⟨i,w,rfl⟩ := h
      exact (wall_smooth (C.glue i w (fun h => hp (mem_iUnion.mpr ⟨i,h⟩)))).1
    exact C.original p hp (fun i w hw => h ⟨i,w,hw⟩)
  · intro i p hp
    by_cases h : p ∈ range wall
    · obtain ⟨z,rfl⟩ := h
      rw [← (T.glue i _ _).mpr ⟨z,rfl,rfl⟩] at hp
      exact (wall_smooth (C.glue i z hp)).2
    exact C.added i p hp h


end IndexGeometry.TOP08.HandleBlockGeometry.Trace
