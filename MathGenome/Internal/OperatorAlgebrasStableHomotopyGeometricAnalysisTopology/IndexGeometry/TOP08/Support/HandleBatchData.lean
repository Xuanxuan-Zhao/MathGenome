import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSchedule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
open Classical

namespace Labels
namespace moves
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {V : Set X} {f g h : Y → X}

theorem const (e : IsEmbedding f) (hf : range f ⊆ V) : moves V f f :=
  ⟨f ∘ Prod.snd,e.continuous.comp continuous_snd,(range_comp_subset_range _ _).trans hf,
    fun _ => e,fun _ => ⟨rfl,rfl⟩⟩

theorem mono (p : moves V f g) {U} (sub : V ⊆ U) : moves U f g := by
  obtain ⟨a,c,r,e,t⟩ := p
  exact ⟨a,c,r.trans sub,e,t⟩

theorem pre (p : moves V f g) {i : Z → Y} (e : IsEmbedding i) :
    moves V (f ∘ i) (g ∘ i) := by
  obtain ⟨a,c,r,b,t⟩ := p
  exact ⟨a ∘ Prod.map id i,c.comp (continuous_id.prodMap e.continuous),
    (range_comp_subset_range _ _).trans r,fun s => (b s).comp e,fun z => t _⟩

theorem post (p : moves V f g) {i : X → Z} (e : IsEmbedding i) :
    moves (range i) (i ∘ f) (i ∘ g) := by
  obtain ⟨a,c,r,b,t⟩ := p
  exact ⟨i ∘ a,e.continuous.comp c,range_comp_subset_range _ _,fun s => e.comp (b s),
    fun z => ⟨congrArg i (t z).1,congrArg i (t z).2⟩⟩

theorem symm (p : moves V f g) : moves V g f := by
  obtain ⟨a,c,r,b,t⟩ := p
  refine ⟨a ∘ Prod.map unitInterval.symm id,c.comp (unitInterval.continuous_symm.prodMap
    continuous_id),(range_comp_subset_range _ _).trans r,fun s => b _,fun z => ?_⟩
  simp only [Function.comp_apply,Prod.map_apply,id_eq,unitInterval.symm_zero,unitInterval.symm_one]
  exact (t z).symm

theorem trans (p : moves V f g) (q : moves V g h) : moves V f h := by
  obtain ⟨a,ca,ra,ba,ta⟩ := p
  obtain ⟨b,cb,rb,bb,tb⟩ := q
  let P : C(Y,X) → Prop := fun u => IsEmbedding u ∧ range u ⊆ V
  have cf : Continuous f := (funext fun y => (ta y).1) ▸ (ba 0).continuous
  have cg : Continuous g := (funext fun y => (ta y).2) ▸ (ba 1).continuous
  have ch : Continuous h := (funext fun y => (tb y).2) ▸ (bb 1).continuous
  let F : ContinuousMap.HomotopyWith ⟨f,cf⟩ ⟨g,cg⟩ P :=
    ⟨⟨⟨a,ca⟩,fun y => (ta y).1,fun y => (ta y).2⟩,
      fun t => ⟨ba t,fun _ ⟨y,e⟩ => ra ⟨(t,y),e⟩⟩⟩
  let G : ContinuousMap.HomotopyWith ⟨g,cg⟩ ⟨h,ch⟩ P :=
    ⟨⟨⟨b,cb⟩,fun y => (tb y).1,fun y => (tb y).2⟩,
      fun t => ⟨bb t,fun _ ⟨y,e⟩ => rb ⟨(t,y),e⟩⟩⟩
  let H := F.trans G
  exact ⟨H,H.continuous,fun _ ⟨z,e⟩ => (H.prop z.1).2 ⟨z.2,e⟩,
    fun t => (H.prop t).1,fun y => ⟨H.apply_zero y,H.apply_one y⟩⟩

theorem target (p : moves V f g) : range g ⊆ V := by
  obtain ⟨a,_,r,_,t⟩ := p
  exact fun _ ⟨x,e⟩ => r ⟨(1,x),(t x).2.trans e⟩

theorem chain (p : moves V f g) (q : moves (range g) g h) : moves V f h :=
  p.trans (q.mono p.target)
end moves

open JointTopology.Surgery.Strip Filter
variable {d : ℕ} {W Y : Body.{0} (d+1)} {M : Closed.{0} d}
  {S : HandleData.Layer W Y M}

theorem stretchMotion [CompactSpace W.X] (b : Signed S) (a : Stretch b.r) :
    moves univ S.old (b.push a ∘ S.old) := by
  let := Y.smooth.topologicalManifold.hausdorff
  let H : I → JointTopology.Surgery.Strip.Band M b.r → JointTopology.Surgery.Strip.Band M b.r :=
    fun t p => (p.1,⟨(1-t.val)*p.2.val + t.val*(b.move a p).2.val,by
      have lo := p.2.property.1
      have hi := p.2.property.2
      have lv := (b.move a p).2.property.1
      have hv := (b.move a p).2.property.2
      constructor
      · rcases t.property.1.eq_or_lt with ht|ht
        · rw [← ht]; simpa using lo
        nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr lo.le),
          mul_pos ht (sub_pos.mpr lv)]
      nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hi),
        mul_nonneg t.property.1 (sub_nonneg.mpr hv)]⟩)
  let F := fun t => Function.extend b.j (b.j ∘ H t) id
  have onB (t p) : F t (b.j p) = b.j (H t p) := b.prod.1.injective.extend_apply _ _ _
  have offB (t y) (hy : y ∉ range b.j) : F t y = y := Function.extend_apply' _ _ _ hy
  have endF (y) : F 0 y = y ∧ F 1 y = b.push a y := by
    by_cases hy : y ∈ range b.j
    · obtain ⟨p,rfl⟩ := hy
      rw [onB,onB,b.push_j]
      constructor <;> apply congrArg b.j <;> exact Prod.ext rfl (Subtype.ext (by simp [H]))
    exact ⟨offB _ _ hy,(offB _ _ hy).trans (b.outside a hy).symm⟩
  have cont : Continuous (Function.uncurry F) := by
    have cm : Continuous (b.move a) := continuous_fst.prodMk
      (((a.smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)).min
        continuous_const).subtype_mk _)
    have ch : Continuous (Function.uncurry H) := by have hs := a.smooth.continuous; unfold Function.uncurry H; fun_prop
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,y⟩
    by_cases hy : y ∈ range b.j
    · obtain ⟨p,rfl⟩ := hy
      have o := (IsOpenEmbedding.id (X := ↥I)).prodMap b.prod.1
      have e : Function.uncurry F ∘ Prod.map id b.j = b.j ∘ Function.uncurry H :=
        funext fun z => onB _ _
      change ContinuousAt _ (Prod.map id b.j (t,p))
      rw [← o.continuousAt_iff,e]
      exact (b.prod.1.continuous.comp ch).continuousAt
    apply continuous_snd.continuousAt.congr
    filter_upwards [(continuous_snd.tendsto (t,y)).eventually (b.stationary a hy)] with z hz
    change z.2 = F z.1 z.2
    by_cases u : z.2 ∈ range b.j
    · obtain ⟨p,hp⟩ := u
      change b.push a z.2 = z.2 at hz
      rw [← hp,b.push_j] at hz
      rw [← hp,onB]
      exact congrArg b.j (Prod.ext rfl (Subtype.ext (by
        simp only [H,b.prod.1.injective hz]; ring)))
    exact (offB _ _ u).symm
  have old := (embeddingPlots (A := W) (B := Y) S.oldEmb).1
  refine ⟨Function.uncurry F ∘ Prod.map id S.old,cont.comp (continuous_id.prodMap old.continuous),
    subset_univ _,?_,fun x => endF _⟩
  intro t
  have ct : Continuous (F t ∘ S.old) := cont.comp (continuous_const.prodMk old.continuous)
  apply (Continuous.isClosedEmbedding ct ?_).isEmbedding
  intro x y e
  apply old.injective
  change F t (S.old x) = F t (S.old y) at e
  have hj {p q} (hp : b.j p ∈ range S.old) (hq : b.j q ∈ range S.old)
      (he : H t p = H t q) : p = q := by
    have ht : (1-t.val)*p.2.val + t.val*(b.move a p).2.val =
        (1-t.val)*q.2.val + t.val*(b.move a q).2.val :=
      congrArg (fun z => z.2.val) he
    rw [b.formula a p hp,b.formula a q hq] at ht
    have mon : StrictMono (fun u => (1-t.val)*u + t.val*a.f u) := by
      intro u v huv
      rcases t.property.1.eq_or_lt with h|h
      · simp [← h,huv]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left huv.le (sub_nonneg.mpr t.property.2))
        (mul_lt_mul_of_pos_left (a.mono huv) h)
    exact Prod.ext (show (H t p).1 = (H t q).1 from congrArg Prod.fst he) (Subtype.ext (mon.injective ht))
  by_cases hx : S.old x ∈ range b.j <;> by_cases hy : S.old y ∈ range b.j
  · obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    rw [← hp,← hq,onB,onB] at e
    exact hp.symm.trans ((congrArg b.j (hj ⟨x,hp.symm⟩ ⟨y,hq.symm⟩ (b.prod.1.injective e))).trans hq)
  · obtain ⟨p,hp⟩ := hx
    rw [← hp,onB,offB _ _ hy] at e
    exact (hy ⟨_,e⟩).elim
  · obtain ⟨q,hq⟩ := hy
    rw [← hq,onB,offB _ _ hx] at e
    exact (hx ⟨_,e.symm⟩).elim
  rwa [offB _ _ hx,offB _ _ hy] at e
open Reorder.Sort in
theorem layerMotion [CompactSpace W.X] (S : HandleData.Layer W Y M) :
    ∃ e : W.X ≃ₜ Y.X, IsDiffeomorphism W.smooth Y.smooth e ∧
      moves univ S.old e ∧ (∀ x, e (S.foot x).val = S.strip (x,1)) ∧
      ∀ x, S.old x ∈ boundary Y.smooth → e x = S.old x := by
  obtain ⟨b⟩ := signedExistence S
  obtain ⟨a⟩ := stretch b.pos
  have hd := b.diffeo a
  refine ⟨asHomeo (X := W) (Y := Y) hd,hd,stretchMotion b a,?_,
    fun x hx => b.push_fixed a hx (mem_range_self _)⟩
  intro x
  change b.push a (S.old (S.foot x).val) = _
  rw [← S.bottom,b.push_bottom]

end Labels
namespace Stages
variable {X : Type} [TopologicalSpace X] {d : ℕ} {A : Atlas X (d+1)}
open C3_1 JointTopology.Surgery.TraceCharts.Prepared
open private compactEmbedding from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
open Reorder.Sort
variable {M N : Closed.{0} d} {C : Cobordism M N}
namespace Place
variable (E : Place A C)
def restrict {M' N' : Closed.{0} d} {D : Cobordism M' N'} {g : D.W.X → C.W.X}
    (hg : IsSmoothEmbedding D.W.smooth C.W.smooth g) : Place A D :=
  let h := compactEmbedding (X := D.W) (Y := C.W) D.compact (paramEmb hg)
  ⟨E.e ∘ g,E.emb.comp h,fun _ n s f x _ =>
    (paramPlots (paramEmb hg) h f x).trans (E.plots _ n s (g ∘ f) x rfl)⟩

theorem low_sub (E : Place A C) : E.low ⊆ range E.e := range_comp_subset_range _ _
theorem high_sub (E : Place A C) : E.high ⊆ range E.e := range_comp_subset_range _ _

theorem BatchModel.realize {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop} {b : HandleOrder.Batch k q C n f} (h : BatchModel b)
    {W : Body.{0} (d+1)} (E : Place (patches W.smooth.smoothStructure.val) C) :
    ∃ T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n,
      T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧
      Rounded T ∧ Labels.batch b E.e (range E.e) T := by
  obtain ⟨T,l,u,r,H,_,marks⟩ := h W E univ isOpen_univ (subset_univ _)
  exact ⟨T,l,u,r,⟨H⟩,E.e ∘ C.incoming.map,E.e ∘ C.outgoing.map,marks⟩

end Place
end Stages

namespace Labels
open SurgeryData
variable {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
  {f : M.X → N.X → Prop}

theorem marks_length (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) :
    (marks b j).length = n := by
  induction b with
  | single => rfl
  | join _ _ _ _ il ir => simp [marks,il,ir]

def FramedMark (a : Mark X M N k q) : Prop :=
  (∃ u : Framing M k q, ∀ z x, a.foot z x ↔ u.a z = x) ∧
  (∃ v : Framing N q k, ∀ z y, a.free z y ↔ v.a z = y)

def Apart (a b : Mark X M N k q) : Prop :=
  (∀ z w x, a.foot z x → b.foot w x → False) ∧
  (∀ z w y, a.free z y → b.free w y → False)

structure Markings (l : List (Mark X M N k q)) (f : M.X → N.X → Prop) : Prop where
  framed : ∀ a ∈ l, FramedMark a
  apart : l.Pairwise Apart
  source : ∀ x, (¬ ∃ y, f x y) ↔ ∃ a ∈ l, ∃ z, a.foot z x
  target : ∀ y, (¬ ∃ x, f x y) ↔ ∃ a ∈ l, ∃ z, a.free z y

theorem markings (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) :
    Markings (marks b j) f := by
  induction b with
  | @single M N C a T =>
    rw [marks]
    constructor
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨⟨a,fun _ _ => Iff.rfl⟩,⟨QuadraticTransport.exchanged T.step.endMap,fun _ _ => Iff.rfl⟩⟩
    · simp
    · intro x
      simp [exterior_domain,mem_range]
    · intro y
      simp [exterior_range,mem_range]
  | @join M K N L R C r s f g cut l h apart il ir =>
    specialize il (j ∘ cut.i)
    specialize ir (j ∘ cut.j)
    obtain ⟨lf⟩ := l.reverse
    obtain ⟨rg⟩ := h.reverse
    have forward (a) (ha : a ∈ marks l (j ∘ cut.i)) z y (hy : a.free z y) :
        ∃ t, g y t := (apart y).resolve_left ((il.target y).mpr ⟨a,ha,z,hy⟩)
    have backward (a) (ha : a ∈ marks h (j ∘ cut.j)) z y (hy : a.foot z y) :
        ∃ t, f t y := (apart y).resolve_right ((ir.source y).mpr ⟨a,ha,z,hy⟩)
    rw [marks]
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with hleft|hright
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hleft
        obtain ⟨old,v,hv⟩ := il.framed u hu
        obtain ⟨w,hw⟩ := rg.pull v fun z => forward u hu z _ ((hv _ _).mpr rfl)
        refine ⟨old,w,fun z t => ⟨?_,?_⟩⟩
        · rintro ⟨y,hy,gy⟩
          obtain rfl := (hv z y).mp hy
          exact rg.unique (hw z) gy
        rintro rfl
        exact ⟨_,(hv _ _).mpr rfl,hw z⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hright
      obtain ⟨⟨v,hv⟩,new⟩ := ir.framed u hu
      obtain ⟨w,hw⟩ := l.pull v fun z => backward u hu z _ ((hv _ _).mpr rfl)
      refine ⟨⟨w,fun z t => ⟨?_,?_⟩⟩,new⟩
      · rintro ⟨y,gy,hy⟩
        obtain rfl := (hv z y).mp hy
        exact l.unique (hw z) gy
      rintro rfl
      exact ⟨_,hw z,(hv _ _).mpr rfl⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (il.apart.imp ?_),List.pairwise_map.mpr (ir.apart.imp ?_),?_⟩
      · intro a b ab
        refine ⟨ab.1,?_⟩
        rintro z w t ⟨u,au,gu⟩ ⟨v,bv,gv⟩
        exact ab.2 z w u au ((h.unique gv gu) ▸ bv)
      · intro a b ab
        refine ⟨?_,ab.2⟩
        rintro z w t ⟨u,gu,au⟩ ⟨v,gv,bv⟩
        exact ab.1 z w u au ((lf.unique gv gu) ▸ bv)
      intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      constructor
      · rintro z w x ux ⟨y,fy,_⟩
        exact (il.source x).mpr ⟨u,hu,z,ux⟩ ⟨y,fy⟩
      rintro z w t ⟨y,_,gy⟩ vt
      exact (ir.target t).mpr ⟨v,hv,w,vt⟩ ⟨y,gy⟩
    · intro x
      constructor
      · intro hx
        by_cases e : ∃ y, f x y
        · obtain ⟨y,fy⟩ := e
          obtain ⟨a,ha,z,hz⟩ := (ir.source y).mp (by
            rintro ⟨t,gt⟩; exact hx ⟨t,y,fy,gt⟩)
          exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem ha),z,y,fy,hz⟩
        obtain ⟨a,ha,z,hz⟩ := (il.source x).mp e
        exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem ha),z,hz⟩
      rintro ⟨a,ha,z,hz⟩ ⟨t,y,fy,gy⟩
      rcases List.mem_append.mp ha with hleft|hright
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hleft
        exact (il.source x).mpr ⟨_,hu,z,hz⟩ ⟨_,fy⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hright
      obtain ⟨w,fw,hw⟩ := hz
      exact (ir.source w).mpr ⟨_,hv,z,hw⟩ ⟨t,(lf.unique fy fw) ▸ gy⟩
    · intro t
      constructor
      · intro ht
        by_cases e : ∃ y, g y t
        · obtain ⟨y,gy⟩ := e
          obtain ⟨a,ha,z,hz⟩ := (il.target y).mp (by
            rintro ⟨x,fx⟩; exact ht ⟨x,y,fx,gy⟩)
          exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem ha),z,y,hz,gy⟩
        obtain ⟨a,ha,z,hz⟩ := (ir.target t).mp e
        exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem ha),z,hz⟩
      rintro ⟨a,ha,z,hz⟩ ⟨x,y,fy,gy⟩
      rcases List.mem_append.mp ha with hleft|hright
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hleft
        obtain ⟨w,hw,gw⟩ := hz
        exact (il.target w).mpr ⟨_,hu,z,hw⟩ ⟨x,(h.unique gy gw) ▸ fy⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hright
      exact (ir.target t).mpr ⟨_,hv,z,hz⟩ ⟨_,gy⟩

theorem outerFaces (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) :
    Nonempty (OuterFaces b j) := by
  have enum : ∃ a : Fin n → Mark X M N k q, List.ofFn a = marks b j := by
    generalize he : marks b j = l
    have h := marks_length b j
    rw [he] at h
    exact h ▸ (show ∃ a : Fin l.length → Mark X M N k q, List.ofFn a = l from
      ⟨l.get,List.ofFn_get l⟩)
  obtain ⟨a,ha⟩ := enum
  have h := markings b j
  rw [← ha] at h
  have fr := List.forall_mem_ofFn_iff.mp h.framed
  choose l hl using fun i => (fr i).1
  choose u hu using fun i => (fr i).2
  have sep : Pairwise (fun i t => Apart (a i) (a t)) := by
    intro i t hit
    rcases lt_or_gt_of_ne hit with e|e
    · exact List.pairwise_ofFn.mp h.apart e
    have p := List.pairwise_ofFn.mp h.apart e
    exact ⟨fun z w x hz hw => p.1 w z x hw hz,fun z w y hz hw => p.2 w z y hw hz⟩
  refine ⟨⟨a,ha,l,u,hl,hu,?_,?_,?_,?_⟩⟩
  · intro i t hit
    apply disjoint_left.mpr
    rintro x ⟨z,rfl⟩ ⟨w,hw⟩
    exact (sep hit).1 z w _ ((hl _ _ _).mpr rfl) ((hl _ _ _).mpr hw)
  · intro i t hit
    apply disjoint_left.mpr
    rintro y ⟨z,rfl⟩ ⟨w,hw⟩
    exact (sep hit).2 z w _ ((hu _ _ _).mpr rfl) ((hu _ _ _).mpr hw)
  · intro x
    apply not_iff_not.mp
    rw [h.source,not_not]
    simp [List.mem_ofFn,hl,mem_range]
  intro y
  apply not_iff_not.mp
  rw [h.target,not_not]
  simp [List.mem_ofFn,hu,mem_range]

theorem graphContinuous (b : HandleOrder.Batch k q C n f)
    {Y : Type} [TopologicalSpace Y] (u : Y → M.X) (v : Y → N.X)
    (h : ∀ t, f (u t) (v t)) : Continuous u ↔ Continuous v := by
  induction b with
  | single T =>
    choose z hz hv using fun t => (h t).2.2
    have eu : Subtype.val ∘ z = u := funext hz
    have ev : T.step.endMap.keep ∘ z = v := funext hv
    rw [← eu,← ev]
    exact (IsEmbedding.subtypeVal.continuous_iff).symm.trans
      T.step.endMap.kept.continuous_iff
  | join _ _ _ _ il ir =>
    choose w hw ew using h
    exact (il u w hw).trans (ir w v ew)

theorem graphPlots (b : HandleOrder.Batch k q C n f)
    {r} {s : Set (SmoothManifolds.ModelData.Euclidean r)}
    (u : s → M.X) (v : s → N.X) (h : ∀ t, f (u t) (v t)) (x : s) :
    charts M.smooth s u x ↔ charts N.smooth s v x := by
  induction b with
  | single T =>
    choose z hz hv using fun t => (h t).2.2
    have eu : Subtype.val ∘ z = u := funext hz
    have ev : T.step.endMap.keep ∘ z = v := funext hv
    rw [← eu,← ev]
    exact T.step.endMap.keepSmooth _ r s z x rfl
  | join _ _ _ _ il ir =>
    choose w hw ew using h
    exact (il u w hw).trans (ir w v ew)

variable {b : HandleOrder.Batch k q C n f} {j : C.W.X → X}

theorem OuterFaces.transport (F : OuterFaces b j) :
    ∃ e : ↥F.oldOutside ≃ₜ ↥F.newOutside,
      (∀ x, f x.val (e x).val) ∧
      ∀ z, matchesAt (fun s g t => charts M.smooth s (Subtype.val ∘ g) t)
        (fun s g t => charts N.smooth s (Subtype.val ∘ g) t) e z := by
  choose u hu using fun x : ↥F.oldOutside => (F.domain _).mpr x.property
  choose v hv using fun y : ↥F.newOutside => (F.image _).mpr y.property
  obtain ⟨rev⟩ := b.reverse
  let e : ↥F.oldOutside ≃ₜ ↥F.newOutside := {
    toFun := fun x => ⟨u x,(F.image _).mp ⟨_,hu x⟩⟩
    invFun := fun y => ⟨v y,(F.domain _).mp ⟨_,hv y⟩⟩
    left_inv := fun x => Subtype.ext (b.unique (hv ⟨u x,(F.image _).mp ⟨_,hu x⟩⟩) (hu x))
    right_inv := fun y => Subtype.ext (rev.unique (hu ⟨v y,(F.domain _).mp ⟨_,hv y⟩⟩) (hv y))
    continuous_toFun := ((graphContinuous b Subtype.val u hu).mp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((graphContinuous b v Subtype.val hv).mpr continuous_subtype_val).subtype_mk _ }
  refine ⟨e,hu,?_⟩
  intro z r s g t _
  exact graphPlots b (Subtype.val ∘ g) (u ∘ g) (fun w => hu (g w)) t

section
variable [TopologicalSpace X] {V : Set X} {j j' : C.W.X → X}

/-- Original blocks are already disjoint before changing any collars.
In a composite, the entire later disk misses the common cut. -/
theorem originalBlocks (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) (ej : IsEmbedding j) :
    (∀ a ∈ marks b j, IsEmbedding a.disk ∧ range a.disk ⊆ range j ∧
      Disjoint (range a.disk) (range (j ∘ C.incoming.map))) ∧
    (marks b j).Pairwise (fun a u => Disjoint (range a.disk) (range u.disk)) := by
  induction b with
  | @single M N C a T =>
    rw [marks]
    refine ⟨?_,by simp⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    refine ⟨ej.comp T.step.glue.blockEmb,range_comp_subset_range T.step.glue.block j,disjoint_left.mpr ?_⟩
    rintro _ ⟨p,rfl⟩ ⟨x,e⟩
    have eq : C.incoming.map x = T.step.glue.block p := ej.injective e
    obtain ⟨w,hw,_⟩ := (T.step.glue.meet _ _).mp ((T.bottom x).trans eq)
    change T.top.map (a.a w) = T.parametrization (x,0) at hw
    rw [T.level] at hw
    exact one_ne_zero (congrArg Prod.snd (T.product.1.1.injective hw))
  | @join M K N L R C r s f g cut l u _ il ir =>
    specialize il (j ∘ cut.i) (ej.comp
      (JointTopology.Surgery.Strip.embeddingPlots (A := L.W) (B := C.W) cut.left).1)
    specialize ir (j ∘ cut.j) (ej.comp
      (JointTopology.Surgery.Strip.embeddingPlots (A := R.W) (B := C.W) cut.right).1)
    have sep (a) (ha : a ∈ marks u (j ∘ cut.j)) :
        Disjoint (range (j ∘ cut.i)) (range a.disk) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨y,rfl⟩ := hx
      obtain ⟨z,e⟩ := (ir.1 _ ha).2.1 h
      obtain ⟨w,_,hw⟩ := (cut.meet y z).mp (ej.injective e.symm)
      exact disjoint_left.mp (ir.1 _ ha).2.2 h ⟨w,by rw [Function.comp_apply,hw]; exact e⟩
    have base : (j ∘ cut.i) ∘ L.incoming.map = j ∘ C.incoming.map :=
      congrArg (j ∘ ·) cut.base
    rw [marks]
    constructor
    · intro a ha
      rw [← base]
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨emb,sub,dis⟩ := il.1 _ hv
        exact ⟨emb,sub.trans (range_comp_subset_range _ _),dis⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨emb,sub,_⟩ := ir.1 _ hv
      exact ⟨emb,sub.trans (range_comp_subset_range _ _),
        (sep v hv).symm.mono_right (range_comp_subset_range _ _)⟩
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr il.2,List.pairwise_map.mpr ir.2,?_⟩
    intro a ha b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact (sep w hw).mono_left (il.1 v hv).2.1

theorem followMarks (b : HandleOrder.Batch k q C n f) (h : moves V j j') :
    List.Forall₂ (follows V) (marks b j) (marks b j') := by
  induction b with
  | single t =>
    exact .cons ⟨rfl,rfl,h.pre t.step.glue.blockEmb⟩ .nil
  | @join M K N L R C r s f g cut l u _ il ir =>
    have hl := il (h.pre (JointTopology.Surgery.Strip.embeddingPlots (A := L.W) (B := C.W) cut.left).1)
    have hr := ir (h.pre (JointTopology.Surgery.Strip.embeddingPlots (A := R.W) (B := C.W) cut.right).1)
    apply List.rel_append
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      refine hl.imp fun a b hab => ⟨hab.1,?_,hab.2.2⟩
      change (fun z y => ∃ x, a.free z x ∧ g x y) = _
      rw [hab.2.1]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    refine hr.imp fun a b hab => ⟨?_,hab.2.1,hab.2.2⟩
    change (fun z x => ∃ y, f x y ∧ a.foot z y) = _
    rw [hab.1]

open C3_1 JointTopology.Surgery.TraceCharts.Prepared Reorder.Sort in
theorem batch.relocate {A : Atlas X (d+1)} {T : HandleBlockGeometry.Trace A ∅ k q n}
    {b : HandleOrder.Batch k q C n f} (lab : batch b j' (range j') T)
    (h : moves V j j') : batch b j V T := by
  obtain ⟨lo,hi,l,u,rl,ru,sl,su,ext,a,ha,pa⟩ := lab
  obtain ⟨F⟩ := outerFaces b j
  have p := followMarks b h
  rw [← F.order,← ha,List.forall₂_iff_get] at p
  have paths (i : Fin n) : follows V (F.label i) (a i) := by
    have e := p.2 i.val (by simpa using i.isLt) (by simpa using i.isLt)
    simpa using e
  refine ⟨lo,hi,(h.pre (faceEmb C.incoming)).trans (l.mono h.target),
    (h.pre (faceEmb C.outgoing)).trans (u.mono h.target),rl,ru,sl,su,ext,F.label,F.order,fun i =>
      ⟨(paths i).2.2.trans ((pa i).1.mono h.target),?_,?_⟩⟩
  · rw [(paths i).1]
    exact (pa i).2.1
  rw [(paths i).2.1]
  exact (pa i).2.2

end
end Labels
end IndexGeometry.TOP08.HandleBlockGeometry
