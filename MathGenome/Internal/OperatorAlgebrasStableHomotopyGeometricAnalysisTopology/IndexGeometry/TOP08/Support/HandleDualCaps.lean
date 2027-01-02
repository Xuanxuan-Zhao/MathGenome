import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualCaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
namespace Trace.TopIndex
open unitInterval
open Classical
variable {T : Trace A S k 0 m} (H : T.Replacement)
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

theorem kept_iff (x : T.N.X) : x ∈ T.keptSet ↔ x ∉ ⋃ i, range (T.foot i) := by
  constructor
  · intro h bad
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp bad
    apply h
    exact mem_iUnion.mpr ⟨i,w,by
      change ‖w.2.val‖ < 1
      rw [Subsingleton.elim w.2.val 0,norm_zero]; exact zero_lt_one,rfl⟩
  · intro h bad
    obtain ⟨i,w,_,rfl⟩ := mem_iUnion.mp bad
    exact h (mem_iUnion.mpr ⟨i,w,rfl⟩)

def keepEquiv : ↥T.keptSet ≃ₜ H.M.X := by
  have sur : Function.Surjective H.keep := by
    intro x
    obtain ⟨z|z,rfl⟩ := H.quotientMap.surjective x
    · exact ⟨z,rfl⟩
    exact (Birth.noSphere z.2.1).elim
  exact H.kept.toHomeomorph.trans (Homeomorph.setCongr sur.range_eq |>.trans
    (Homeomorph.Set.univ _))

def old (y : H.M.X) : T.N.X := ((keepEquiv H).symm y).val

theorem old_keep (x : ↥T.keptSet) : old H (H.keep x) = x.val :=
  congrArg Subtype.val ((keepEquiv H).symm_apply_apply x)

theorem keep_old (y : H.M.X) : H.keep ((keepEquiv H).symm y) = y :=
  (keepEquiv H).apply_symm_apply y

theorem old_emb : IsEmbedding (old H) :=
  IsEmbedding.subtypeVal.comp (keepEquiv H).symm.isEmbedding

theorem old_away (y : H.M.X) : old H y ∉ ⋃ i, range (T.foot i) :=
  (kept_iff _).mp ((keepEquiv H).symm y).property

theorem old_plot (y : H.M.X) :
    matchesAt (charts H.M.smooth) (charts T.N.smooth) (old H) y := by
  intro n s f x _
  have h := H.keepSmooth _ n s ((keepEquiv H).symm ∘ f) x rfl
  rw [show H.keep ∘ (keepEquiv H).symm ∘ f = f from funext fun z => keep_old H (f z)] at h
  exact h.symm

def cyl (z : H.M.X × I) := T.cyl (old H z.1,σ z.2)

theorem cyl_zero (y : H.M.X) : cyl H (y,0) = H.upper y := by
  change T.cyl (old H y,σ 0) = _
  rw [symm_zero]
  exact (H.oldEnd ((keepEquiv H).symm y)).symm.trans (congrArg H.upper (keep_old H y))

theorem cyl_smooth (p : H.M.X × I) :
    matchesAt (pair (charts H.M.smooth) (ambient Subtype.val)) (tests A) (cyl H) p := by
  intro n s f x _
  let v := Prod.snd ∘ f
  have b : ambient Subtype.val s v x ↔ ambient Subtype.val s (σ ∘ v) x :=
    ⟨ProductRegion.symm_plot,fun hv => by simpa [Function.comp_def] using ProductRegion.symm_plot hv⟩
  exact (and_congr (old_plot H _ n s (Prod.fst ∘ f) x rfl) b).trans
    (T.product _ (old_away H _) n s (fun z => (old H (f z).1,σ (v z))) x rfl)

def component (T : Trace A S k 0 m) (i : Fin m) :=
  T.cyl '' {z | z.1 ∈ range (T.foot i)} ∪ range (T.disk i)

theorem component_disjoint : Pairwise fun i j => Disjoint (component T i) (component T j) := by
  intro i j h
  apply disjoint_left.mpr
  rintro _ (⟨p,hp,rfl⟩|⟨p,rfl⟩) (⟨z,hz,e⟩|⟨z,e⟩)
  · obtain rfl := T.cylinder.injective e
    exact disjoint_left.mp (T.apart h) hp hz
  · obtain ⟨w,rfl,_⟩ := (T.glue j _ _).mp e.symm
    exact disjoint_left.mp (T.apart h) hp ⟨w,rfl⟩
  · obtain ⟨w,rfl,_⟩ := (T.glue i _ _).mp e
    exact disjoint_left.mp (T.apart h) ⟨w,rfl⟩ hz
  exact disjoint_left.mp (T.separate h) ⟨p,rfl⟩ ⟨z,e⟩

theorem component_exterior (i : Fin m) : Disjoint (range (cyl H)) (component T i) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨y,t⟩,rfl⟩ (⟨z,hz,e⟩|⟨z,e⟩)
  · obtain rfl := T.cylinder.injective (show T.cyl z = T.cyl (old H y,σ t) from e)
    exact old_away H y (mem_iUnion.mpr ⟨i,hz⟩)
  obtain ⟨w,h,_⟩ := (T.glue i (old H y,σ t) z).mp e.symm
  exact old_away H y (mem_iUnion.mpr ⟨i,w,(congrArg Prod.fst h).symm⟩)

/-- A parametrization of the cap together with its incoming collar.
Smoothness is a separate question at the internal gluing sphere. -/
structure Ball (T : Trace A S k 0 m) where
  map : Fin m → Handle k 0 → X
  emb : ∀ i, IsEmbedding (map i)
  image : ∀ i, range (map i) = component T i
  edge : ∀ i w, map i (wall w) = T.cyl (T.foot i w,0)
  center : ∀ i p, p.1.val = 0 → map i p = T.disk i p

theorem ball_exists [T2Space X] (T : Trace A S k 0 m) : Nonempty (Ball T) := by
  choose b hb using T.exists_stretched
  refine ⟨⟨b,fun i => (hb i).1,fun i => (hb i).2.2.2,?_,?_⟩⟩
  · intro i w
    exact (hb i).2.2.1 (wall w).1 w 0 (by simp [wall])
  · intro i p hp
    exact (hb i).2.1 p.1 p.1 p.2 (by simp [hp])

variable (B : Ball T)

def reverse : Trace A S 0 k m where
  N := H.M
  compact := H.compact
  cyl := cyl H
  cylinder := T.cylinder.comp ((old_emb H).prodMap symmHomeomorph.isEmbedding)
  foot := H.insert
  framed i := ⟨H.inserted i,H.insertSmooth i⟩
  apart := H.apart
  interiorFeet := H.interior_insert
  disk i := B.map i ∘ Prod.swap
  disks i := (B.emb i).comp (Homeomorph.prodComm _ _).isEmbedding
  separate i j h := (component_disjoint (T := T) h).mono
    (by rw [← B.image]; exact range_comp_subset_range _ _)
    (by rw [← B.image]; exact range_comp_subset_range _ _)
  glue i p z := by
    constructor
    · intro h
      exfalso
      apply disjoint_left.mp (component_exterior H i) (mem_range_self p)
      rw [h,← B.image]
      exact ⟨_,rfl⟩
    · rintro ⟨w,_⟩
      exact (Birth.noSphere w.1).elim
  fixed := by
    rintro ⟨x,t⟩
    rw [← H.side]
    change T.cyl (old H x,σ t) ∈ S ↔ H.upper x ∈ S
    rw [← cyl_zero]
    exact (T.fixed _).trans (T.fixed (old H x,σ 0)).symm
  away i := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ hs
    have h := (B.image i).subset (mem_range_self z.swap)
    rcases h with ⟨p,hp,e⟩|hd
    · exact disjoint_left.mp (T.interiorFeet i) hp ((T.fixed p).mp (e.symm ▸ hs))
    exact disjoint_left.mp (T.away i) hd hs
  product p _ := cyl_smooth H p
  bottom x := by
    rw [show (fun y => cyl H (y,0)) = H.upper from funext (cyl_zero H)]
    exact H.smooth x

theorem low : (reverse H B).low = T.high := by
  change range (fun y => cyl H (y,0)) = _
  rw [show (fun y => cyl H (y,0)) = H.upper from funext (cyl_zero H),H.image]

theorem high : (reverse H B).high = T.low := by
  ext x
  constructor
  · rintro (⟨⟨y,t⟩,⟨ht,_⟩,rfl⟩|hd)
    · change t = 1 at ht
      subst t
      exact ⟨old H y,by change _ = T.cyl (old H y,σ 1); rw [symm_one]⟩
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hd
    let w : Wall k 0 := (⟨p.2.val,hp⟩,p.1)
    exact ⟨T.foot i w,(B.edge i w).symm⟩
  · rintro ⟨x,rfl⟩
    by_cases h : x ∈ T.keptSet
    · refine Or.inl ⟨(H.keep ⟨x,h⟩,1),⟨rfl,Birth.old _⟩,?_⟩
      change T.cyl (old H (H.keep ⟨x,h⟩),σ 1) = _
      rw [symm_one,old_keep]
    rw [kept_iff,not_not] at h
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,(wall w).swap,w.1.property,B.edge i w⟩)

theorem reverse_disk (i : Fin m) :
    range ((reverse H B).disk i) = component T i := by
  rw [← B.image]
  exact Set.Subset.antisymm (range_comp_subset_range Prod.swap (B.map i))
    (by rintro _ ⟨z,rfl⟩; exact ⟨z.swap,rfl⟩)

theorem region : (reverse H B).region = T.region := by
  ext x
  constructor
  · rintro (⟨p,rfl⟩|hd)
    · exact Or.inl ⟨_,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hd
    rw [reverse_disk] at hi
    rcases hi with ⟨z,_,hz⟩|h
    · exact Or.inl ⟨z,hz⟩
    exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  · rintro (⟨⟨y,t⟩,rfl⟩|hd)
    · by_cases h : y ∈ T.keptSet
      · refine Or.inl ⟨(H.keep ⟨y,h⟩,σ t),?_⟩
        change T.cyl (old H (H.keep ⟨y,h⟩),σ (σ t)) = _
        rw [symm_symm,old_keep]
      rw [kept_iff,not_not] at h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,(reverse_disk H B i).symm.subset
        (Or.inl ⟨(y,t),hi,rfl⟩)⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hd
    exact Or.inr (mem_iUnion.mpr ⟨i,(reverse_disk H B i).symm.subset (Or.inr hi)⟩)

theorem faces [T2Space X] : FacesReversed T (reverse H B) := by
  apply faces_of_axes H _ (region H B) (low H B) (high H B)
  · intro i w
    exact (Birth.noSphere w.1).elim
  · intro i w
    exact (B.edge i w).symm
  · intro x y e
    have eq : T.cyl (x.val,1) = T.cyl (old H y.val,σ 0) := e
    have ex : x.val = old H y.val := congrArg Prod.fst (T.cylinder.injective eq)
    change T.cyl (old H y.val,σ 1) = _
    rw [symm_one,ex]
  · intro i
    have full : T.extendedCore i = component T i := by
      ext y
      constructor
      · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
        · exact Or.inr ⟨_,rfl⟩
        exact Or.inl ⟨_,⟨_,rfl⟩,rfl⟩
      · rintro (⟨⟨x,t⟩,⟨w,e⟩,rfl⟩|⟨z,rfl⟩)
        · change T.foot i w = x at e
          subst x
          refine Or.inr ⟨(w.1,t),?_⟩
          exact congrArg T.cyl (Prod.ext (congrArg (T.foot i)
            (Prod.ext rfl (Subsingleton.elim _ _))) rfl)
        exact Or.inl ⟨z.1,congrArg (T.disk i) (Prod.ext rfl (Subsingleton.elim _ _))⟩
    rw [full,← B.image]
    exact Set.Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact ⟨_,rfl⟩)
      (by rintro _ ⟨z,rfl⟩
          exact ⟨z.1,congrArg (B.map i) (Prod.ext rfl (Subsingleton.elim _ _))⟩)
  · intro i
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact Or.inl ⟨z,(B.center i _ rfl)⟩
    · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
      · exact ⟨z,(B.center i _ rfl).symm⟩
      exact (Birth.noSphere p.1).elim

theorem reversal [T2Space X] (hr : Rounded (reverse H B)) (V : Set X)
    (hd : ∀ i, Disjoint V (range (T.disk i)))
    (sat : ∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) :
    Reversal V T (reverse H B) := by
  have avoid (z : T.N.X × I) (hz : T.cyl z ∈ V) : z.1 ∈ T.keptSet := by
    rw [kept_iff]
    intro bad
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp bad
    exact disjoint_left.mp (hd i) (sat z hz 1)
      ⟨wall w,((T.glue i (z.1,1) _).mpr ⟨w,Prod.ext hw.symm rfl,rfl⟩).symm⟩
  refine ⟨low H B,high H B,region H B,hr,⟨_,HEq.rfl,faces H B⟩,?_,?_⟩
  · intro x hx
    let u : ↥T.keptSet := ⟨x,avoid (x,0) (hx 0)⟩
    exact ⟨H.keep u,fun t => congrArg T.cyl (Prod.ext (old_keep H u) rfl)⟩
  · intro i
    rw [reverse_disk]
    apply disjoint_left.mpr
    rintro x hx (⟨z,hz,rfl⟩|h)
    · exact (kept_iff _).mp (avoid z hx) (mem_iUnion.mpr ⟨i,hz⟩)
    exact disjoint_left.mp (hd i) hx h

def replacement : (reverse H B).Replacement where
  M := T.N
  compact := T.compact
  upper x := T.cyl (x,0)
  emb := T.cylinder.comp (isEmbedding_graph continuous_const)
  image := (high H B).symm
  smooth := T.bottom
  side := Set.ext fun x => T.fixed (x,0)
  keep y := old H y.val
  insert := T.foot
  kept := (old_emb H).comp IsEmbedding.subtypeVal
  inserted i := (T.framed i).1
  apart := T.apart
  keepSmooth y n s f x _ := old_plot H _ n s (Subtype.val ∘ f) x rfl
  insertSmooth i := (T.framed i).2
  meet y i w := by
    constructor
    · intro e
      exact (old_away H y.val (mem_iUnion.mpr ⟨i,w,e.symm⟩)).elim
    · rintro ⟨z,_⟩
      exact (Birth.noSphere z.1).elim
  quotientMap := by
    haveI := T.N.smooth.topologicalManifold.hausdorff
    letI := (reverse H B).compact
    haveI : CompactSpace ↥(reverse H B).keptSet :=
      isCompact_iff_compactSpace.mp (by
        rw [show (reverse H B).keptSet = univ from eq_univ_of_forall (fun _ => Birth.old _)]
        exact isCompact_univ)
    have co : Continuous (Sum.elim (fun y : ↥(reverse H B).keptSet => old H y.val)
        (Function.uncurry T.foot)) :=
      ((old_emb H).continuous.comp continuous_subtype_val).sumElim
        (continuous_prod_of_discrete_left.mpr (fun i => (T.framed i).1.continuous))
    apply co.isClosedMap.isQuotientMap co
    intro y
    by_cases h : y ∈ T.keptSet
    · exact ⟨.inl ⟨H.keep ⟨y,h⟩,Birth.old _⟩,old_keep H ⟨y,h⟩⟩
    rw [kept_iff,not_not] at h
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp h
    exact ⟨.inr (i,w),rfl⟩
  oldEnd y := by
    change T.cyl (old H y.val,0) = T.cyl (old H y.val,σ 1)
    rw [symm_one]
  newEnd i w := (B.edge i w).symm
  width := H.width
  pos := H.pos
  seam _ p := (Birth.noSphere p.1.1).elim
  product _ := by
    haveI : IsEmpty (Rim 0 k) := ⟨fun w => Birth.noSphere w.1⟩
    exact ⟨.of_isEmpty _,fun y => isEmptyElim y⟩
  center _ p := (Birth.noSphere p.1.1).elim
  sides _ p := (Birth.noSphere p.1.1).elim

def Ball.regular (B : Ball T) :=
  ∀ i z, matchesAt (handlePlots k 0) (tests A) (B.map i) z

theorem rounded (C : AttachmentCharts T) (hb : B.regular) :
    Rounded (reverse C.H B) := by
  haveI : IsEmpty (Rim 0 k) := ⟨fun w => Birth.noSphere w.1⟩
  let R := Birth.emptyRimModel C (replacement C.H B) rfl
  have empty (i) : (R i).zone = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨p,_⟩
    exact isEmptyElim p
  refine ⟨{
    dim := (Nat.add_comm _ _).trans C.dim
    H := replacement C.H B
    rimChart := R
    original := fun z _ _ => cyl_smooth C.H z
    added := ?_
    glue := fun _ w => (Birth.noSphere w.1).elim
    tube := fun _ => ∅
    room := fun i => ⟨isOpen_empty,by rintro _ ⟨w,_⟩; exact (Birth.noSphere w.1).elim⟩
    collared := fun i => ⟨isEmptyElim,.of_subsingleton _,fun z => isEmptyElim z,
      fun z => isEmptyElim z,fun z => isEmptyElim z,by
        haveI : IsEmpty (Wall 0 k) := ⟨fun w => Birth.noSphere w.1⟩
        exact Eq.symm (eq_empty_of_forall_notMem (by
          rintro _ (⟨w,_⟩|⟨p,_⟩)
          · exact Birth.noSphere w.1
          exact isEmptyElim p))⟩
    apart := fun i j _ => by simp
    inside := fun i => by simp
    localize := fun i z h => by simp [empty] at h
    separate := fun i j _ => by simp [empty]
    start := C.finish
    finish := C.start
    bottom := by rw [low,region]; exact C.top
    top := by rw [high,region]; exact C.bottom
    exterior := ?_ }⟩
  · intro i p _ _ n s f x _
    refine Iff.trans ?_ (hb i _ n s (Prod.swap ∘ f) x rfl)
    have ds : ContDiff ℝ (⊤ : ℕ∞) (@Prod.swap (V 0) (V k)) := contDiff_snd.prodMk contDiff_fst
    have dt : ContDiff ℝ (⊤ : ℕ∞) (@Prod.swap (V k) (V 0)) := contDiff_snd.prodMk contDiff_fst
    exact ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ds.contDiffOn,
      fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dt.contDiffOn⟩
  obtain ⟨a,ha,hs,hx⟩ := C.exterior
  refine ⟨a,ha,hs,fun y _ t => ?_⟩
  have out : old C.H y ∉ ⋃ i, C.tube i := by
    intro bad
    obtain ⟨i,hi⟩ := mem_iUnion.mp bad
    obtain ⟨f,_,_,_,_,e⟩ := C.collared i
    rw [e] at hi
    rcases hi with hw|⟨z,_⟩
    · exact old_away C.H y (mem_iUnion.mpr ⟨i,hw⟩)
    exact Birth.noSphere z.1.2
  obtain ⟨⟨w,hw,fw⟩,z,hz,fz⟩ := hx _ out t
  change (∃ v : ↥C.finish.base, v.val = T.cyl (old C.H y,σ 0) ∧
    ∀ u : I, u.val = a*t.val → C.finish.map (v,t) = T.cyl (old C.H y,σ u)) ∧
    ∃ v : ↥C.start.base, v.val = T.cyl (old C.H y,σ 1) ∧
    ∀ u : I, u.val = 1-a*t.val → C.start.map (v,t) = T.cyl (old C.H y,σ u)
  rw [symm_zero,symm_one]
  exact ⟨⟨z,hz,fun u hu => fz _ (by change 1-u.val = _; rw [hu])⟩,
    w,hw,fun u hu => fw _ (by change 1-u.val = _; rw [hu]; ring)⟩

theorem reflected [T2Space X] (C : AttachmentCharts T) (hb : B.regular) : T.Reflected := by
  intro V _ hd sat
  exact ⟨_,reversal C.H B (rounded B C hb) V hd sat⟩

end Trace.TopIndex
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

namespace TopIndex
open scoped ContDiff
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact
variable {T : Trace A S k 0 m}

theorem smoothPieces (C : AttachmentCharts T) :
    (∀ p, matchesAt T.cylPlots (tests A) T.cyl p) ∧
    ∀ i p, matchesAt (handlePlots k 0) (tests A) (T.disk i) p := by
  refine ⟨fun p => (smooth_off_rim C).1 _ ?_,fun i p => (smooth_off_rim C).2 _ _ ?_⟩
  · intro h
    obtain ⟨_,z,_⟩ := mem_iUnion.mp h
    exact Birth.noSphere z.1.2
  · rintro ⟨z,_⟩
    exact Birth.noSphere z.1.2

theorem inner_matches (z : Handle k 0) :
    matchesAt (handlePlots k 0) (handlePlots k 0) innerDisk z := by
  intro n s f x _
  let r := fun z : V k × V 0 => ((1/2:ℝ) • z.1,z.2)
  let l := fun z : V k × V 0 => ((2:ℝ) • z.1,z.2)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hr.contDiffOn
  · intro h
    obtain ⟨U,o,m,g,hg,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hl.contDiffOn
    exact ⟨U,o,m,g,hg,e.trans (Eventually.of_forall fun y => by
      simp [l,Function.comp_def,innerDisk,smul_smul])⟩

theorem outer_matches (z : Wall k 0 × I) :
    matchesAt (pair (wallPlots k 0) (ambient Subtype.val)) (handlePlots k 0) outerDisk z := by
  intro n s f x _
  let w := @Prod.fst (Wall k 0) I
  let t := fun p : Wall k 0 × I => p.2.val
  have a := Birth.radial_test w t 1 (-1/2) (by norm_num)
    (fun p => by unfold t; linarith [p.2.property.2]) s f x
  have e : (fun p => ((w p).2.val,(1+(-1/2)*t p) • (w p).1.val)) =
      fun p => ((outerDisk p).2.val,(outerDisk p).1.val) := by
    funext p
    exact Prod.ext rfl (congrArg (fun c : ℝ => c • p.1.1.val)
      (by change 1+(-1/2)*p.2.val = 1-p.2.val/2; ring))
  rw [e] at a
  refine ((Birth.triple w t s f x).symm.trans a).trans ?_
  have ds : ContDiff ℝ ∞ (@Prod.swap (V 0) (V k)) := contDiff_snd.prodMk contDiff_fst
  have dt : ContDiff ℝ ∞ (@Prod.swap (V k) (V 0)) := contDiff_snd.prodMk contDiff_fst
  exact ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ds.contDiffOn,
    fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dt.contDiffOn⟩

lemma smooth_halves (C : AttachmentCharts T) {i : Fin m} {b : Handle k 0 → X}
    (hb : IsEmbedding b) (hi : b ∘ innerDisk = T.disk i)
    (ho : ∀ p, matchesAt (pair (wallPlots k 0) (ambient Subtype.val)) (tests A)
      (b ∘ outerDisk) p)
    (z : Handle k 0) (hz : ‖z.1.val‖ ≠ 1/2) :
    matchesAt (handlePlots k 0) (tests A) b z := by
  have ei : IsEmbedding (@innerDisk k 0) :=
    ((show Continuous (@innerDisk k 0) by unfold innerDisk; fun_prop).isClosedEmbedding inner_inj).isEmbedding
  have eo : IsEmbedding (@outerDisk k 0) :=
    ((show Continuous (@outerDisk k 0) by unfold outerDisk; fun_prop).isClosedEmbedding outer_inj).isEmbedding
  have cov (y : Handle k 0) : y ∈ range innerDisk ∨ y ∈ range outerDisk := by
    obtain ⟨p|p,rfl⟩ := halves_surjective y
    · exact Or.inl ⟨p,rfl⟩
    exact Or.inr ⟨p,rfl⟩
  rcases cov z with ⟨p,rfl⟩|⟨p,rfl⟩
  · apply throughPatch ei inner_matches hb handleLocal handleCont p
    · have no : innerDisk p ∉ range outerDisk := by
        rintro ⟨w,e⟩
        obtain ⟨ht,hw⟩ := (halves_meet w p).mp e
        apply hz
        rw [← e,outer_norm,ht]
        norm_num
      exact mem_of_superset ((isCompact_range eo.continuous).isClosed.isOpen_compl.mem_nhds no)
        (fun y hy => (cov y).resolve_right hy)
    · rw [hi]
      exact (smoothPieces C).2 i p
  · apply throughPatch eo outer_matches hb handleLocal handleCont p
    · have no : outerDisk p ∉ range innerDisk := by
        rintro ⟨w,e⟩
        have ht := ((halves_meet p w).mp e.symm).1
        apply hz
        rw [outer_norm,ht]
        norm_num
      exact mem_of_superset ((isCompact_range ei.continuous).isClosed.isOpen_compl.mem_nhds no)
        (fun y hy => (cov y).resolve_left hy)
    · exact ho p

theorem smooth_away_half (C : AttachmentCharts T) {i} {b} (hb : T.Stretched i b)
    (z : Handle k 0) (hz : ‖z.1.val‖ ≠ 1/2) :
    matchesAt (handlePlots k 0) (tests A) b z := by
  refine smooth_halves C (i := i) hb.1 ?_ ?_ z hz
  · funext x
    exact hb.2.1 (innerDisk x).1 x.1 x.2 (by
      change x.1.val = (2:ℝ) • (1/2:ℝ) • x.1.val
      rw [smul_smul]; norm_num)
  · intro p
    let j := fun u : Wall k 0 × I => (T.foot i u.1,u.2)
    have he : b ∘ outerDisk = T.cyl ∘ j := funext fun u =>
      hb.2.2.1 (outerDisk u).1 u.1 u.2 rfl
    rw [he]
    intro n s f x _
    exact (and_congr ((T.framed i).2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
      ((smoothPieces C).1 _ n s (j ∘ f) x rfl)
end TopIndex
end IndexGeometry.TOP08.HandleBlockGeometry.Trace

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology Filter SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d n : ℕ}

namespace Interior
variable (W : CornerManifold n X)

def locus : Set X :=
  {x | ∃ c ∈ W.atlas, x ∈ c.2.source ∧ (c.2 x).val ∈ interior (orthantSet n c.1)}

theorem mem_of_depth {x : X} {c : CornerChart n X} (hc : c ∈ W.atlas)
    (hx : x ∈ c.2.source) (hz : modelDepth (c.2 x) = 0) : x ∈ locus W := by
  refine ⟨c,hc,hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  have h : activeCoordinates (c.2 x) = ∅ := Finset.card_eq_zero.mp hz
  have pos (i : Fin n) (hi : i.val < c.1.val) : 0 < (c.2 x).val i := by
    refine lt_of_le_of_ne ((c.2 x).property i hi) ?_
    intro he
    have hm : i ∈ activeCoordinates (c.2 x) := by simp [activeCoordinates,hi,he]
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  change ∀ᶠ v in 𝓝 (c.2 x).val, ∀ i : Fin n, i.val < c.1.val → 0 ≤ v i
  apply eventually_all.mpr
  intro i
  by_cases hi : i.val < c.1.val
  · exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (pos i hi))).mono
      fun _ h _ => le_of_lt h
  exact Eventually.of_forall fun _ h => (hi h).elim

theorem isOpen_locus : IsOpen (locus W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨c,hc,hx,hi⟩
  have h := (continuous_subtype_val.continuousAt.comp (c.2.continuousAt hx)).preimage_mem_nhds
    (isOpen_interior.mem_nhds hi)
  exact mem_of_superset (inter_mem (c.2.open_source.mem_nhds hx) h)
    (fun _ hy => ⟨c,hc,hy.1,hy.2⟩)

theorem test_chart {c : CornerChart n X} (hc : c ∈ W.atlas)
    {l} (s : Set (Euclidean l)) (f : s → X) (x : s) (hx : f x ∈ c.2.source) :
    tests (cornerAtlas W) s f x ↔
      ContinuousAt f x ∧ ambient (fun y => (c.2 y).val) s f x := by
  refine ⟨fun h => ⟨h.1,h.2 _ ⟨c,hc,rfl⟩ hx⟩,?_⟩
  rintro ⟨co,B,ob,mb,g,hg,eg⟩
  refine ⟨co,?_⟩
  rintro _ ⟨b,hb,rfl⟩ hx'
  change f x ∈ b.2.source at hx'
  let e := c.2.symm.trans b.2
  have hm : c.2 (f x) ∈ e.source :=
    ⟨c.2.map_source hx,by change c.2.symm (c.2 (f x)) ∈ b.2.source; rwa [c.2.left_inv hx]⟩
  obtain ⟨U,ou,mu,F,hF,h⟩ := (W.maximal.1.2 c hc b hb).1 ⟨_,hm⟩
  have eq : g x.val = (c.2 (f x)).val := eg.eq_of_nhds
  have mg : g x.val ∈ U := eq.symm ▸ mu
  refine ⟨B ∩ g ⁻¹' U,hg.continuousOn.isOpen_inter_preimage ob ou,⟨mb,mg⟩,F ∘ g,
    hF.comp (hg.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [eg,co.preimage_mem_nhds (c.2.open_source.mem_nhds hx),
    co.preimage_mem_nhds (b.2.open_source.mem_nhds hx'),
    ((hg.continuousOn.continuousAt (ob.mem_nhds mb)).comp
      (continuous_subtype_val.continuousAt (x := x))).preimage_mem_nhds (ou.mem_nhds mg)]
      with y he hc' hb' hy
  change g y.val = (c.2 (f y)).val at he
  have m : c.2 (f y) ∈ e.source := ⟨c.2.map_source hc',by
    change c.2.symm (c.2 (f y)) ∈ b.2.source; rw [c.2.left_inv hc']; exact hb'⟩
  change F (g y.val) = (b.2 (f y)).val
  rw [he]
  have r := h ⟨_,m⟩ (show (c.2 (f y)).val ∈ U by rw [← he]; exact hy)
  exact r.trans (congrArg (fun z => (b.2 z).val) (c.2.left_inv hc'))

def coordinates {k : Fin (n+1)} :
    OpenPartialHomeomorph (Orthant n k) (Euclidean n) := by
  let g := fun v : Euclidean n => if h : v ∈ orthantSet n k then (⟨v,h⟩ : Orthant n k)
    else ⟨0,fun _ _ => le_rfl⟩
  have he : EqOn (Subtype.val ∘ g) id (interior (orthantSet n k)) :=
    fun v hv => by simp only [Function.comp_apply,g,dite_eq_left (interior_subset hv),id_eq]
  exact {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior (orthantSet n k)
    target := interior (orthantSet n k)
    map_source' := fun _ h => h
    map_target' := fun v h => by
      change (Subtype.val ∘ g) v ∈ interior _
      rw [he h]; exact h
    left_inv' := fun _ h => Subtype.ext (he h)
    right_inv' := fun _ h => he h
    open_source := isOpen_interior.preimage continuous_subtype_val
    open_target := isOpen_interior
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_id.congr he) }

theorem manifold :
    ∃ M : Manifold n .euclidean ↥(locus W),
      boundary M = ∅ ∧ ∀ {l} (s : Set (Euclidean l)) (f : s → ↥(locus W)) (x : s),
        charts M s f x ↔ restricted (cornerAtlas W) (locus W) s f x := by
  letI := W.hausdorff
  letI := W.secondCountable
  let P : Plots ↥(locus W) := restricted (cornerAtlas W) (locus W)
  let A := {c : ModelChart n .euclidean ↥(locus W) | DGlue.Tests P c}
  have cov : SmoothManifolds.AtlasData.IsAtlas A := by
    intro x
    letI : Nonempty ↥(locus W) := ⟨x⟩
    obtain ⟨c,hc,hx,hi⟩ := x.property
    let j := (isOpen_locus W).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    let u : Euclidean n ≃ₜ ModelSpace n .euclidean := (Homeomorph.Set.univ _).symm
    let a := ((j.trans c.2).trans coordinates).trans u.toOpenPartialHomeomorph
    refine ⟨a,?_,⟨⟨⟨mem_univ _,hx⟩,hi⟩,mem_univ _⟩⟩
    intro l s f z hz
    exact (test_chart W hc s (Subtype.val ∘ f) z hz.1.1.2).trans
      (and_congr IsEmbedding.subtypeVal.continuousAt_iff.symm Iff.rfl)
  obtain ⟨M,_,hb,h⟩ := DGlue.assemble P ∅ cov (fun _ ha => ha)
    (fun _ _ _ _ => Iff.rfl) (by intros; contradiction)
  exact ⟨M,hb,h⟩

end Interior
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology Filter SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d n : ℕ}

theorem Interior.extend (W : CornerManifold n X) {K : Set (Euclidean n)}
    (hk : IsCompact K) (hd : UniqueDiffOn ℝ K) (f : K → X) (hf : IsEmbedding f)
    (hp : ∀ x, matchesAt (ambient Subtype.val) (tests (cornerAtlas W)) f x)
    (hi : ∀ x, f x ∈ locus W) :
    ∃ (U : Set (Euclidean n)) (_ : IsOpen U) (inc : K ⊆ U) (j : U → X),
      openProduct (ambient Subtype.val) (tests (cornerAtlas W)) j ∧
      ∀ x : K, j ⟨x.val,inc x.property⟩ = f x := by
  obtain ⟨M,hb,ht⟩ := manifold W
  let B : Body n := ⟨↥(locus W),.euclidean,M⟩
  let g := fun x => (⟨f x,hi x⟩ : ↥(locus W))
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp hf
  have hm : ∀ z, matchesAt (ambient Subtype.val) (charts M) g z := by
    intro z k s l x hx
    exact (hp z k s l x hx).trans (ht s (g ∘ l) x).symm
  obtain ⟨U,ou,inc,j,hj,eq⟩ := RelativeTrace.extendInterior (W := B) hk hd g hg hm
    (fun x => show g x ∉ boundary M by rw [hb]; exact notMem_empty _)
  refine ⟨U,ou,inc,Subtype.val ∘ j,⟨(isOpen_locus W).isOpenEmbedding_subtypeVal.comp hj.1,?_⟩,
    fun x => congrArg Subtype.val (eq x)⟩
  intro z k s l x hx
  exact (hj.2 z k s l x hx).trans (ht s (j ∘ l) x)

namespace Trace.TopIndex
variable {k m : ℕ} {W : CornerManifold (d+1) X} {S : Set X}
    {T : Trace (cornerAtlas W) S k 0 m}

theorem cap_extension (C : AttachmentCharts T) (i : Fin m)
    (hi : ∀ p, T.disk i p ∈ Interior.locus W) :
    ∃ (U : Set (V k)) (_ : IsOpen U) (inc : ∀ p : Handle k 0, p.1.val ∈ U) (j : U → X),
      openProduct (ambient Subtype.val) (tests (cornerAtlas W)) j ∧
      ∀ p, j ⟨p.1.val,inc p⟩ = T.disk i p := by
  have dim : k = d+1 := C.dim
  subst k
  let E : V (d+1) ≃L[ℝ] Euclidean (d+1) := PiLp.continuousLinearEquiv 2 ℝ _
  let K := E '' Metric.closedBall 0 1
  have km (y : Euclidean (d+1)) : y ∈ K ↔ ‖E.symm y‖ ≤ 1 := by
    unfold K
    rw [E.image_eq_preimage_symm]
    simp
  have hk : IsCompact K := (isCompact_closedBall _ _).image E.continuous
  have hd : UniqueDiffOn ℝ K := by
    apply uniqueDiffOn_convex ((convex_closedBall (0 : V (d+1)) 1).linear_image
      E.toLinearEquiv.toLinearMap)
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_lt E.symm.continuous.norm continuous_const).mem_nhds
      (show ‖E.symm 0‖ < 1 by simp)) (fun x h => (km x).mpr (le_of_lt h))
  let l := fun x : K => ((⟨E.symm x.val,(km _).mp x.property⟩,⟨0,by simp⟩) : Handle (d+1) 0)
  have el : IsEmbedding l := by
    apply IsEmbedding.of_comp (g := fun p : Handle (d+1) 0 => p.1.val)
      (by unfold l; fun_prop) (continuous_subtype_val.comp continuous_fst)
    exact E.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have ml (z) : matchesAt (ambient Subtype.val) (tests (cornerAtlas W)) (T.disk i ∘ l) z := by
    intro n s f x _
    refine Iff.trans ?_ ((smoothPieces C).2 i _ n s (l ∘ f) x rfl)
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
        (E.symm.contDiff.prodMk (contDiff_const (c := (0 : V 0)))).contDiffOn
    · intro h
      have r := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
        (E.contDiff.comp (contDiff_fst (E := V (d+1)) (F := V 0))).contDiffOn
      unfold ambient at r ⊢
      simpa only [Function.comp_def,l,E.apply_symm_apply] using r
  obtain ⟨O,ho,sub,j,hj,eq⟩ := Interior.extend W hk hd _ ((T.disks i).comp el) ml
    (fun x => hi (l x))
  let U := E ⁻¹' O
  let g : U → O := fun x => ⟨E x.val,x.property⟩
  have op : IsOpenEmbedding g := .of_comp _ ho.isOpenEmbedding_subtypeVal
    (E.toHomeomorph.isOpenEmbedding.comp (ho.preimage E.continuous).isOpenEmbedding_subtypeVal)
  have inc (p : Handle (d+1) 0) : p.1.val ∈ U :=
    sub ((km _).mpr (by rw [E.symm_apply_apply]; exact p.1.property))
  refine ⟨U,ho.preimage E.continuous,inc,j ∘ g,⟨hj.1.comp op,?_⟩,?_⟩
  · intro z n s f x _
    refine Iff.trans ?_ (hj.2 _ n s (g ∘ f) x rfl)
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) E.contDiff.contDiffOn
    · intro h
      have r := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) E.symm.contDiff.contDiffOn
      unfold ambient at r ⊢
      simpa only [Function.comp_def,g,E.symm_apply_apply] using r
  · intro p
    let x : K := ⟨E p.1.val,(km _).mpr (by rw [E.symm_apply_apply]; exact p.1.property)⟩
    exact (eq x).trans (congrArg (T.disk i) (Prod.ext
      (Subtype.ext (E.symm_apply_apply _)) (Subsingleton.elim _ _)))

end Trace.TopIndex
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology Filter SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

theorem Schedule.initial_in_past (D : Schedule A L U S c) (n : ℕ) : L ⊆ D.past n := by
  induction n with
  | zero =>
    rw [D.begin_eq]
    apply D.start.symm.subset.trans
    --]
    exact fun y hy => ⟨(⟨y,hy⟩,0),D.initial.zero _⟩
  | succ n ih =>
    by_cases h : n < d+2
    · rw [D.step ⟨n,h⟩]
      exact ih.trans (subset_union_left.trans subset_union_left)
    rw [D.full _ (by omega)]
    exact subset_univ _

theorem Schedule.last_in_future (D : Schedule A L U S c) (n : ℕ) : U ⊆ D.future n := by
  induction n with
  | zero =>
    rw [D.future_first]
    apply D.last.symm.subset.trans
    --]
    exact ProductRegion.top_subset _
  | succ n ih =>
    by_cases h : n < d+2
    · rw [D.future_step ⟨n,h⟩]
      exact ih.trans (subset_union_left.trans subset_union_left)
    rw [Schedule.future,dite_eq_right (by omega)]
    exact subset_univ _

theorem Sided.trace_depth {W : CornerManifold (d+1) X} (p : Sided W L U S c)
    (i : Fin (d+2)) {x : X} (h : x ∈ (p.trace i).region)
    (hl : x ∉ (p.trace i).low) (hu : x ∉ (p.trace i).high) (hs : x ∉ S) :
    x ∈ Interior.locus W := by
  have hn : x ∉ L ∪ U := by
    rintro (a|a)
    · exact hl ((p.meet i).subset ⟨p.toSchedule.initial_in_past _ a,h⟩)
    have f := p.toSchedule.future_meet i.rev
    rw [Fin.rev_rev] at f
    exact hu (f.subset ⟨p.toSchedule.last_in_future _ a,h⟩)
  obtain ⟨a,ha,hx⟩ := W.maximal.1.1 x
  exact Interior.mem_of_depth W ha hx (by rw [p.depth a ha x hx,ite_eq_right hn,ite_eq_right hs])

theorem Trace.TopIndex.disk_inside (T : Trace A S k 0 m) (i : Fin m) (z : Handle k 0) :
    T.disk i z ∈ T.region ∧ T.disk i z ∉ T.low ∧ T.disk i z ∉ T.high ∧ T.disk i z ∉ S := by
  refine ⟨Or.inr (mem_iUnion.mpr ⟨i,z,rfl⟩),?_,?_,disjoint_left.mp (T.away i) ⟨_,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,h,_⟩ := (T.glue i (x,0) z).mp hx
    exact zero_ne_one (congrArg Prod.snd h)
  · rintro (⟨p,⟨_,hp⟩,he⟩|hd)
    · obtain ⟨w,h,_⟩ := (T.glue i p z).mp he
      exact hp (mem_iUnion.mpr ⟨i,w,by
        change ‖w.2.val‖ < 1
        rw [Subsingleton.elim w.2.val 0,norm_zero]; exact zero_lt_one,(congrArg Prod.fst h).symm⟩)
    obtain ⟨j,w,hw,_⟩ := mem_iUnion.mp hd
    exact Birth.noSphere ⟨w.2.val,hw⟩

end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.TopIndex
open JointTopology HandleData Set Topology Filter SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k 0 m}
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

theorem foot_open (C : AttachmentCharts T) (i : Fin m) : IsOpenEmbedding (T.foot i) := by
  obtain ⟨f,_,_,_,_,e⟩ := C.collared i
  have he : range f = ∅ := eq_empty_of_forall_notMem (by
    rintro _ ⟨p,_⟩
    exact Birth.noSphere p.1.2)
  rw [he,union_empty] at e
  exact ⟨(T.framed i).1,e ▸ (C.room i).1⟩

theorem wall_manifold (C : AttachmentCharts T) (i : Fin m) :
    ∃ M : Manifold d T.N.kind (Wall k 0), boundary M = ∅ ∧
      ∀ {l} (s : Set (Euclidean l)) (f : s → Wall k 0) (x : s),
        charts M s f x ↔ wallPlots k 0 s f x := by
  let B := {a : ModelChart d T.N.kind (Wall k 0) | DGlue.Tests (wallPlots k 0) a ∧
    ∀ y ∈ a.source, (a y).val ∉ SmoothManifolds.BoundaryData.modelFace d T.N.kind}
  have cov : SmoothManifolds.AtlasData.IsAtlas B := by
    intro w
    letI : Nonempty (Wall k 0) := ⟨w⟩
    obtain ⟨a,ha,hw⟩ := T.N.smooth.smoothStructure.property.1.1 (T.foot i w)
    let j := (foot_open C i).toOpenPartialHomeomorph _
    refine ⟨j.trans a,⟨?_,?_⟩,mem_univ _,hw⟩
    · intro l s f z hz
      exact ((T.framed i).2 _ l s f z rfl).trans
        ((DGlue.testChart T.N.smooth ha s (T.foot i ∘ f) z hz.2).trans
          (and_congr (T.framed i).1.continuousAt_iff.symm Iff.rfl))
    · intro y hy hface
      exact disjoint_left.mp (T.interiorFeet i) (mem_range_self y)
        ((SmoothManifolds.intrinsicBoundary_iff_chart T.N.smooth a ha _ hy.2).mpr hface)
  obtain ⟨M,_,hb,h⟩ := DGlue.assemble (wallPlots k 0) ∅ cov (fun _ ha => ha.1)
    (fun _ ha y hy => iff_of_false (notMem_empty _) (ha.2 y hy)) (by intros; contradiction)
  exact ⟨M,hb,h⟩

structure Shell (k d : ℕ) where
  kind : SmoothManifolds.ModelKind
  base : Manifold d kind (Wall k 0)
  baseTest : ∀ {l} (s : Set (Euclidean l)) (f : s → Wall k 0) (x : s),
    charts base s f x ↔ wallPlots k 0 s f x
  space : Manifold (d+1) .halfSpace (Wall k 0 × I)
  test : ∀ {l} (s : Set (Euclidean l)) (f : s → Wall k 0 × I) (x : s),
    charts space s f x ↔ pair (wallPlots k 0) (ambient Subtype.val) s f x
  edge : ∀ p, p ∈ boundary space ↔ p.2 = 0 ∨ p.2 = 1

theorem shell_exists (C : AttachmentCharts T) (i : Fin m) : Nonempty (Shell k d) := by
  obtain ⟨M,hb,h⟩ := wall_manifold C i
  let L : Closed d := ⟨⟨Wall k 0,T.N.kind,M⟩,inferInstanceAs (CompactSpace (Wall k 0)),hb⟩
  obtain ⟨P⟩ := Surgery.TraceCharts.productCylinder L
  refine ⟨⟨_,M,h,P.S,?_,?_⟩⟩
  · intro l s f x
    exact (P.product s f x).symm.trans (and_congr (h s (Prod.fst ∘ f) x) Iff.rfl)
  · rintro ⟨w,t⟩
    change (w,t) ∈ boundary P.S ↔ _
    rw [P.bd]
    constructor
    · rintro (⟨x,e⟩|⟨x,e⟩)
      · exact Or.inl (congrArg Prod.snd e).symm
      · exact Or.inr (congrArg Prod.snd e).symm
    · change t = 0 ∨ t = 1 → _
      rintro (rfl|rfl)
      · exact Or.inl ⟨w,rfl⟩
      exact Or.inr ⟨w,rfl⟩

def tube (T : Trace A S k 0 m) (i : Fin m) (p : Wall k 0 × I) :=
  T.cyl (T.foot i p.1,p.2)

theorem tube_emb (T : Trace A S k 0 m) (i) : IsEmbedding (tube T i) :=
  T.cylinder.comp ((T.framed i).1.prodMap IsEmbedding.id)

theorem tube_smooth (C : AttachmentCharts T) (i) (p) :
    matchesAt (pair (wallPlots k 0) (ambient Subtype.val)) (tests A) (tube T i) p := by
  intro n s f x _
  exact (and_congr ((T.framed i).2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
    ((smoothPieces C).1 _ n s (fun y => (T.foot i (f y).1,(f y).2)) x rfl)

theorem tube_disk (T : Trace A S k 0 m) (i) (p z) :
    tube T i p = T.disk i z ↔ p.2 = 1 ∧ wall p.1 = z := by
  rw [tube,T.glue]
  constructor
  · rintro ⟨w,e,rfl⟩
    have hw := (T.framed i).1.injective (show T.foot i p.1 = T.foot i w from congrArg Prod.fst e)
    exact ⟨congrArg Prod.snd e,congrArg wall hw⟩
  · rintro ⟨h,e⟩
    exact ⟨p.1,Prod.ext rfl h,e⟩

theorem component_eq (T : Trace A S k 0 m) (i) :
    component T i = range (tube T i) ∪ range (T.disk i) := by
  unfold component
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,⟨w,hw⟩,rfl⟩
    change T.foot i w = y at hw
    subst y
    exact ⟨(w,t),rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p.1,rfl⟩,rfl⟩

/-- Radial chart extended past the unit sphere on the original cap. -/
structure Extension (T : Trace A S k 0 m) (i : Fin m) where
  U : Set (V k)
  op : IsOpen U
  inc : ∀ p : Handle k 0, p.1.val ∈ U
  j : U → X
  prod : openProduct (ambient Subtype.val) (tests A) j
  eq : ∀ p, j ⟨p.1.val,inc p⟩ = T.disk i p

variable {i : Fin m} (E : Extension T i)

theorem Extension.onWall (w : Wall k 0) :
    E.j ⟨w.1.val,E.inc (wall w)⟩ = tube T i (w,1) :=
  (E.eq (wall w)).trans ((tube_disk T i (w,1) _).mpr ⟨rfl,rfl⟩).symm

theorem Extension.tube_norm (v : E.U) (p) (e : E.j v = tube T i p) :
    1 ≤ ‖v.val‖ ∧ (‖v.val‖ = 1 ↔ p.2 = 1) := by
  have aux (h : ‖v.val‖ ≤ 1) : ‖v.val‖ = 1 ∧ p.2 = 1 := by
    let z : Handle k 0 := (⟨v.val,h⟩,⟨0,by simp⟩)
    obtain ⟨ht,hw⟩ := (tube_disk T i p z).mp (e.symm.trans (E.eq z))
    exact ⟨(congrArg (fun a : Handle k 0 => ‖a.1.val‖) hw).symm.trans p.1.1.property,ht⟩
  refine ⟨le_of_not_gt (fun h => h.ne (aux h.le).1),fun h => (aux h.le).2,?_⟩
  intro ht
  have eq : v = ⟨p.1.1.val,E.inc (wall p.1)⟩ :=
    E.prod.1.injective (e.trans ((congrArg (tube T i) (Prod.ext rfl ht :
      p = (p.1,1))).trans (E.onWall p.1).symm))
  rw [eq]; exact p.1.1.property

theorem component_nhds [T2Space X] (C : AttachmentCharts T) (i : Fin m)
    (w : Wall k 0) : component T i ∈ 𝓝 (tube T i (w,1)) := by
  haveI := T.compact
  let B := (T.foot i '' univ)ᶜ
  have cl : IsClosed B := by rw [show B = (range (T.foot i))ᶜ by simp [B]]; exact
    (foot_open C i).isOpen_range.isClosed_compl
  let D := T.cyl '' {z | z.1 ∈ B}
  have dc : IsClosed D := ((cl.preimage continuous_fst).isCompact.image T.cylinder.continuous).isClosed
  have no : tube T i (w,1) ∉ D := by
    rintro ⟨z,hz,he⟩
    have h := T.cylinder.injective (show T.cyl z = T.cyl (T.foot i w,1) from he)
    subst z
    exact hz ⟨w,trivial,rfl⟩
  have hz : T.cyl (T.foot i w,1) ∉ (C.rimChart i).zone := by
    rintro ⟨p,_⟩
    exact Birth.noSphere p.1.2
  obtain ⟨U,r,_,hw,hr,_,j,l,h,hj,_,_,h0,he⟩ := C.glue i w hz
  have hj0 : tube T i (w,1) ∈ range j := by
    let p : U × Ico (0:ℝ) r := (⟨w,hw⟩,⟨0,le_rfl,hr⟩)
    refine ⟨(p.1,⟨0,neg_lt_zero.mpr hr,hr⟩),?_⟩
    rw [(he p _ rfl).1,(h0 p rfl).1]; rfl
  apply mem_of_superset (inter_mem (hj.1.isOpen_range.mem_nhds hj0)
    (dc.isOpen_compl.mem_nhds no))
  rintro _ ⟨⟨⟨u,t⟩,rfl⟩,hn⟩
  rcases le_total 0 t.val with ht|ht
  · let p : U × Ico (0:ℝ) r := (u,⟨t.val,ht,t.property.2⟩)
    have eq := (he p t rfl).1
    refine Or.inl ⟨l p,?_,eq.symm⟩
    by_contra bad
    exact hn ⟨l p,show (l p).1 ∉ T.foot i '' univ by rw [image_univ]; exact bad,eq.symm⟩
  · let p : U × Ico (0:ℝ) r := (u,⟨-t.val,by linarith,by linarith [t.property.1]⟩)
    let s : Ioo (-r) r := ⟨-t.val,by linarith,by linarith [t.property.1]⟩
    exact Or.inr ⟨h p,((he p s rfl).2 t (neg_neg _).symm).symm⟩

theorem Extension.width [T2Space X] (C : AttachmentCharts T) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : Wall k 0, ∀ t : Ico (0:ℝ) r,
      ∃ ht : (1+t.val) • w.1.val ∈ E.U,
        E.j ⟨_,ht⟩ ∈ component T i ∧ E.j ⟨_,ht⟩ ∉ T.low := by
  let B := E.j ⁻¹' (interior (component T i) ∩ T.lowᶜ)
  haveI := T.compact
  have cl : IsClosed T.low := (isCompact_range (T.cylinder.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (0:I)))))).isClosed
  have op : IsOpen (Subtype.val '' B) := E.op.isOpenMap_subtype_val _
    ((isOpen_interior.inter cl.isOpen_compl).preimage E.prod.1.continuous)
  let f := fun p : Wall k 0 × ℝ => (1+p.2) • p.1.1.val
  have hf : Continuous f := by unfold f; fun_prop
  have h : (univ : Set (Wall k 0)) ×ˢ {(0:ℝ)} ⊆ f ⁻¹' (Subtype.val '' B) := by
    rintro ⟨w,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    refine ⟨⟨_,E.inc (wall w)⟩,?_,by simp [f,wall]⟩
    change E.j ⟨w.1.val,E.inc (wall w)⟩ ∈ interior _ ∩ T.lowᶜ
    rw [E.onWall]
    refine ⟨mem_interior_iff_mem_nhds.mpr (component_nhds C i w),?_⟩
    rintro ⟨x,hx⟩
    exact zero_ne_one (congrArg Prod.snd (T.cylinder.injective
      (show T.cyl (x,0) = T.cyl (T.foot i w,1) from hx)))
  obtain ⟨_,V,_,ov,ha,hv,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage hf) h
  obtain ⟨r,hr,hs⟩ : ∃ r : ℝ, 0 < r ∧ Ico 0 r ⊆ V :=
    exists_Ico_subset_of_mem_nhds (ov.mem_nhds (hv (mem_singleton 0))) ⟨1,one_pos⟩
  refine ⟨min r (1/2),lt_min hr (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro w t
  obtain ⟨z,hz,e⟩ := sub (a := (w,t.val)) ⟨ha (mem_univ _),
    hs ⟨t.property.1,t.property.2.trans_le (min_le_left _ _)⟩⟩
  have m : (1+t.val) • w.1.val ∈ E.U := by change f (w,t.val) ∈ E.U; rw [← e]; exact z.property
  refine ⟨m,?_⟩
  rw [← show z = ⟨_,m⟩ from Subtype.ext e]
  exact ⟨interior_subset hz.1,hz.2⟩

abbrev Band (k : ℕ) (r : ℝ) := Wall k 0 × Ico (0:ℝ) r
variable {r : ℝ}

def ray (p : Band k r) := (1+p.2.val) • p.1.1.val

lemma ray_norm (p : Band k r) : ‖ray p‖ = 1+p.2.val := by
  rw [ray,norm_smul,Real.norm_of_nonneg (by linarith [p.2.property.1]),p.1.1.property,mul_one]

lemma ray_emb : IsEmbedding (@ray k r) := by
  let U := range (@ray k r)
  have hp (z : ↥U) : 0 < ‖z.val‖ := by
    obtain ⟨_,p,rfl⟩ := z
    rw [ray_norm]; linarith [p.2.property.1]
  have ht (z : ↥U) : ‖z.val‖-1 ∈ Ico (0:ℝ) r := by
    obtain ⟨_,p,rfl⟩ := z
    rw [ray_norm,add_sub_cancel_left]; exact p.2.property
  let inv : ↥U → Band k r := fun z =>
    ((⟨‖z.val‖⁻¹ • z.val,by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp z).le),inv_mul_cancel₀ (hp z).ne']⟩,
      ⟨0,by simp⟩),⟨_,ht z⟩)
  have ci : Continuous inv := by
    have ne (z : ↥U) : ‖z.val‖ ≠ 0 := (hp z).ne'
    unfold inv
    fun_prop (disch := exact ne _)
  have li : Function.LeftInverse inv (rangeFactorization (@ray k r)) := by
    intro p
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext (Subsingleton.elim _ _))) (Subtype.ext ?_)
    · change ‖ray p‖⁻¹ • ray p = _
      rw [ray_norm,ray,inv_smul_smul₀ (by linarith [p.2.property.1] : 1+p.2.val ≠ 0)]
    · change ‖ray p‖-1 = _
      rw [ray_norm,add_sub_cancel_left]
  have co : Continuous (@ray k r) := by unfold ray; fun_prop
  exact IsEmbedding.subtypeVal.comp (li.isEmbedding ci co.rangeFactorization)

lemma ray_test (p : Band k r) :
    matchesAt (pair (wallPlots k 0) (ambient Subtype.val)) (ambient id) ray p := by
  intro n s f x _
  let w : Band k r → Wall k 0 := Prod.fst
  let t := fun p : Band k r => p.2.val
  have a := Birth.radial_test w t 1 1 one_ne_zero
    (fun p => by unfold t; linarith [p.2.property.1]) s f x
  simp only [one_mul] at a
  refine ((Birth.triple w t s f x).symm.trans a).trans ?_
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
      (contDiff_snd (E := V 0) (F := V k)).contDiffOn
  · intro h
    have e : (fun p => ((w p).2.val,(1+t p) • (w p).1.val)) =
        (fun z : V k => ((0 : V 0),z)) ∘ ray := by
      funext p; exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [e]
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
      ((contDiff_const (c := (0 : V 0))).prodMk contDiff_id).contDiffOn

lemma Extension.lift [T2Space X] (C : AttachmentCharts T) :
    ∃ r : ℝ, 0 < r ∧ ∃ (sub : ∀ p : Band k r, ray p ∈ E.U)
      (g : Band k r → Wall k 0 × I), ∀ p,
        tube T i (g p) = E.j ⟨_,sub p⟩ ∧ (g p).2 ≠ 0 := by
  obtain ⟨r,hr,_,h⟩ := E.width C
  let sub := fun p : Band k r => (h p.1 p.2).choose
  refine ⟨r,hr,sub,?_⟩
  have ex (p : Band k r) : E.j ⟨ray p,sub p⟩ ∈ range (tube T i) := by
    have hc : E.j ⟨ray p,sub p⟩ ∈ component T i := (h p.1 p.2).choose_spec.1
    rw [component_eq] at hc
    rcases hc with hh|⟨z,hz⟩
    · exact hh
    have eq : z.1.val = ray p := congrArg Subtype.val
      (E.prod.1.injective ((E.eq z).trans hz))
    have le := z.1.property
    change ‖z.1.val‖ ≤ 1 at le
    rw [eq,ray_norm] at le
    have ht : p.2.val = 0 := by linarith [p.2.property.1]
    refine ⟨(p.1,1),(E.onWall p.1).symm.trans (congrArg E.j (Subtype.ext ?_))⟩
    change p.1.1.val = ray p
    simp [ray,ht]
  choose g hg using ex
  refine ⟨g,fun p => ⟨hg p,fun he => (h p.1 p.2).choose_spec.2 ?_⟩⟩
  refine ⟨T.foot i (g p).1,?_⟩
  exact (congrArg T.cyl (Prod.ext rfl he.symm : (_, (0:I)) =
    (T.foot i (g p).1,(g p).2))).trans (hg p)

open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

abbrev Shell.body (D : Shell k d) : Body (d+1) :=
  ⟨Wall k 0 × I, .halfSpace, D.space⟩

def Shell.standard (D : Shell k d) : Collar D.base D.body (fun w => (w,1)) where
  width := 1/2
  pos := by norm_num
  j := Prod.map id Birth.back
  base := fun w => Prod.ext rfl (Subtype.ext (by simp [Birth.back]))
  inward := by
    intro p
    rw [D.edge]
    change Birth.back p.2 = 0 ∨ Birth.back p.2 = 1 ↔ _
    simp only [Subtype.ext_iff, Birth.back]
    change 1-p.2.val = 0 ∨ 1-p.2.val = 1 ↔ p.2.val = 0
    constructor
    · rintro (h|h) <;> linarith [p.2.property.2]
    · intro h; right; linarith
  product := by
    refine ⟨IsOpenEmbedding.id.prodMap Birth.back_open,?_⟩
    intro p n s f x _
    refine Iff.trans ?_ (D.test s (Prod.map id Birth.back ∘ f) x).symm
    refine and_congr (D.baseTest s (Prod.fst ∘ f) x) ?_
    let l := fun t : ℝ => 1-t
    have dl : ContDiff ℝ ∞ l := by unfold l; fun_prop
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dl.contDiffOn
    · intro h
      obtain ⟨U,o,m,g,hg,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dl.contDiffOn
      exact ⟨U,o,m,g,hg,e.trans (Eventually.of_forall fun y => by
        change 1 - (1-(f y).2.val) = (f y).2.val; ring)⟩

lemma Extension.lift_open {sub : ∀ p : Band k r, ray p ∈ E.U}
    {g : Band k r → Wall k 0 × I}
    (h : ∀ p, tube T i (g p) = E.j ⟨_,sub p⟩) : IsOpenEmbedding g := by
  let a : Band k r → E.U := fun p => ⟨_,sub p⟩
  have ha : IsEmbedding a := IsEmbedding.subtypeVal.of_comp_iff.mp ray_emb
  have eq : tube T i ∘ g = E.j ∘ a := funext h
  refine ⟨(tube_emb T i).of_comp_iff.mp (eq.symm ▸ E.prod.1.isEmbedding.comp ha : IsEmbedding (tube T i ∘ g)),?_⟩
  have e : range g = tube T i ⁻¹' (E.j '' {v : E.U | ‖v.val‖ < 1+r}) := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨a p,show ‖ray p‖ < 1+r by rw [ray_norm]; linarith [p.2.property.2],(h p).symm⟩
    · rintro ⟨v,hv,ev⟩
      change ‖v.val‖ < 1+r at hv
      have lo := (E.tube_norm v y ev).1
      have pos : 0 < ‖v.val‖ := by linarith
      let p : Band k r :=
        ((⟨‖v.val‖⁻¹ • v.val,by
          rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']⟩,
          ⟨0,by simp⟩),⟨‖v.val‖-1,by constructor <;> linarith⟩)
      refine ⟨p,(tube_emb T i).injective ((h p).trans ((congrArg E.j (Subtype.ext ?_)).trans ev))⟩
      change (1+(‖v.val‖-1)) • ‖v.val‖⁻¹ • v.val = v.val
      rw [show 1+(‖v.val‖-1) = ‖v.val‖ by ring,smul_inv_smul₀ pos.ne']
  rw [e]
  exact (E.prod.1.isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)).preimage
    (tube_emb T i).continuous

lemma Extension.collar [T2Space X] (C : AttachmentCharts T) (D : Shell k d) :
    ∃ J : Collar D.base D.body (fun w => (w,1)), ∀ p : Band k J.width,
      ∃ h : ray p ∈ E.U, tube T i (J.j p) = E.j ⟨_,h⟩ := by
  obtain ⟨r,hr,sub,g,h⟩ := E.lift C
  let a : Band k r → E.U := fun p => ⟨_,sub p⟩
  have eq : tube T i ∘ g = E.j ∘ a := funext fun p => (h p).1
  refine ⟨⟨r,hr,g,?_,?_,E.lift_open (sub := sub) (fun p => (h p).1),?_⟩,fun p => ⟨sub p,(h p).1⟩⟩
  · intro w
    apply (tube_emb T i).injective
    rw [(h _).1,← E.onWall]
    exact congrArg E.j (Subtype.ext (by simp [ray]))
  · intro p
    rw [D.edge,or_iff_right (h p).2,← (E.tube_norm (a p) (g p) (h p).1.symm).2]
    change ‖ray p‖ = 1 ↔ _
    rw [ray_norm]; simp
  · intro p n s f x _
    refine Iff.trans (and_congr (D.baseTest s (Prod.fst ∘ f) x) Iff.rfl) ?_
    refine Iff.trans (ray_test _ n s f x rfl) ?_
    refine Iff.trans (E.prod.2 _ n s (a ∘ f) x rfl) ?_
    rw [← Function.comp_assoc,← eq,Function.comp_assoc]
    exact (tube_smooth C i _ n s (g ∘ f) x rfl).symm.trans (D.test _ _ _).symm

structure Correction (E : Extension T i) where
  F : (Wall k 0 × I) ≃ₜ (Wall k 0 × I)
  top : ∀ w, F (w,1) = (w,1)
  bottom : ∀ w, F (w,0) = (w,0)
  smooth : ∀ p, matchesAt (pair (wallPlots k 0) (ambient Subtype.val)) (tests A)
    (tube T i ∘ F) p
  width : ℝ
  pos : 0 < width
  near : ∀ p : Wall k 0 × I, 1-p.2.val < width →
    ∃ h : (2:ℝ) • (outerDisk p).1.val ∈ E.U,
      tube T i (F p) = E.j ⟨_,h⟩

lemma Extension.correct [T2Space X] (C : AttachmentCharts T) : Nonempty (Correction E) := by
  obtain ⟨D⟩ := shell_exists C i
  obtain ⟨J,hJ⟩ := E.collar C D
  let O := {p : Wall k 0 × I | p.2 ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun continuous_snd continuous_const
  have sub : (fun w : Wall k 0 => (w,(1:I))) '' univ ⊆ O := by
    rintro _ ⟨w,_,rfl⟩; exact one_ne_zero
  obtain ⟨f,r,hf,hs,ht,hr,ha,hb,hc⟩ :=
    CollarComparison.compareCollars D.standard J univ isCompact_univ O ho sub
  obtain ⟨g,hg,hl,hu⟩ := hf.2
  let F : (Wall k 0 × I) ≃ₜ (Wall k 0 × I) :=
    { toFun := f
      invFun := g
      left_inv := hl
      right_inv := hu
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hg x).1 }
  refine ⟨⟨F,fun w => ht ⟨w,mem_univ _,rfl⟩,?_,?_,r,hr,?_⟩⟩
  · intro w
    by_contra h
    exact hs (subset_closure (show (w,(0:I)) ∈ {x | f x ≠ x} from h)) rfl
  · intro p n s u x _
    exact (D.test s u x).symm.trans ((DGlue.diffeoPlots hf u x).trans
      ((D.test s (F ∘ u) x).trans (tube_smooth C i _ n s (F ∘ u) x rfl)))
  · intro p hp
    have lo : 0 ≤ 1-p.2.val := sub_nonneg.mpr p.2.property.2
    let a : Ico (0:ℝ) D.standard.width := ⟨_,lo,hp.trans_le ha⟩
    let b : Ico (0:ℝ) J.width := ⟨_,lo,hp.trans_le hb⟩
    have e : F p = J.j (p.1,b) := by
      have ep : D.standard.j (p.1,a) = p := Prod.ext rfl
        (Subtype.ext (by change 1-(1-p.2.val) = p.2.val; ring))
      exact (congrArg F ep.symm).trans (hc p.1 (mem_univ _) a b rfl hp)
    obtain ⟨h,hj⟩ := hJ (p.1,b)
    have eq : (2:ℝ) • (outerDisk p).1.val = ray (p.1,b) := by
      change (2:ℝ) • (1-p.2.val/2) • p.1.1.val = (1+(1-p.2.val)) • p.1.1.val
      rw [smul_smul]; congr 1; ring
    refine ⟨eq.symm ▸ h,(congrArg (tube T i) e).trans (hj.trans (congrArg E.j (Subtype.ext eq.symm)))⟩

variable {E} (G : Correction E)

lemma Correction.glue [T2Space X] :
    ∃ b : Handle k 0 → X, IsEmbedding b ∧ range b = component T i ∧
      b ∘ innerDisk = T.disk i ∧ b ∘ outerDisk = tube T i ∘ G.F := by
  let f := Sum.elim (@innerDisk k 0) outerDisk
  let a := tube T i ∘ G.F
  let g := Sum.elim (T.disk i) a
  have cf : Continuous f := by unfold f innerDisk outerDisk; fun_prop
  have ia : IsEmbedding a := (tube_emb T i).comp G.F.isEmbedding
  have cg : Continuous g := continuous_sumElim.mpr ⟨(T.disks i).continuous,ia.continuous⟩
  have meet (p : Wall k 0 × I) (z : Handle k 0) :
      outerDisk p = innerDisk z ↔ a p = T.disk i z := by
    rw [halves_meet,show a p = tube T i (G.F p) from rfl,tube_disk]
    constructor
    · rintro ⟨ht,e⟩
      rw [show G.F p = (p.1,1) from (congrArg G.F (Prod.ext rfl ht :
        p = (p.1,1))).trans (G.top p.1)]
      exact ⟨rfl,e⟩
    · rintro ⟨ht,e⟩
      have ep : p = ((G.F p).1,1) :=
        G.F.injective ((Prod.ext rfl ht : G.F p = ((G.F p).1,1)).trans (G.top _).symm)
      rw [ep]; exact ⟨rfl,e⟩
  have kernel (x y) : f x = f y ↔ g x = g y := by
    cases x <;> cases y
    · exact inner_inj.eq_iff.trans (T.disks i).injective.eq_iff.symm
    · exact eq_comm.trans ((meet _ _).trans eq_comm)
    · exact meet _ _
    · exact outer_inj.eq_iff.trans ia.injective.eq_iff.symm
  have sur : Function.Surjective f := halves_surjective
  let b := g ∘ Function.surjInv sur
  have hb (x) : b (f x) = g x := (kernel _ _).mp (Function.surjInv_eq sur _)
  have cb : Continuous b :=
    (cf.isClosedMap.isQuotientMap cf sur).continuous_iff.mpr
      (show Continuous (b ∘ f) from cg.congr fun x => (hb x).symm)
  have ib : Function.Injective b := by
    intro x y h
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    rw [hb,hb] at h
    exact (kernel _ _).mpr h
  refine ⟨b,(cb.isClosedEmbedding ib).isEmbedding,?_,funext fun x => hb (.inl x),
    funext fun x => hb (.inr x)⟩
  rw [component_eq]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := sur z
    rw [hb]
    cases p with
    | inl u => exact Or.inr ⟨u,rfl⟩
    | inr u => exact Or.inl ⟨G.F u,rfl⟩
  · rintro (⟨p,rfl⟩|⟨z,rfl⟩)
    · obtain ⟨q,rfl⟩ := G.F.surjective p
      exact ⟨_,hb (.inr q)⟩
    exact ⟨_,hb (.inl z)⟩

open private handleCont handleLocal from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

variable {b : Handle k 0 → X}

lemma Correction.join (hi : b ∘ innerDisk = T.disk i)
    (ho : b ∘ outerDisk = tube T i ∘ G.F)
    (z : Handle k 0) (hz : 2*‖z.1.val‖ < 1+G.width) :
    ∃ h : (2:ℝ) • z.1.val ∈ E.U, b z = E.j ⟨_,h⟩ := by
  obtain ⟨p|p,rfl⟩ := halves_surjective z
  · change ∃ h : (2:ℝ) • (innerDisk p).1.val ∈ E.U, b (innerDisk p) = E.j ⟨_,h⟩
    have eq : (2:ℝ) • (innerDisk p).1.val = p.1.val := by
      change (2:ℝ) • (1/2:ℝ) • p.1.val = _
      rw [smul_smul]; norm_num
    refine ⟨eq.symm ▸ E.inc p,(congrFun hi p).trans ((E.eq p).symm.trans
      (congrArg E.j (Subtype.ext eq.symm)))⟩
  · change 2*‖(outerDisk p).1.val‖ < 1+G.width at hz
    rw [outer_norm] at hz
    obtain ⟨h,e⟩ := G.near p (by linarith)
    exact ⟨h,(congrFun ho p).trans e⟩

lemma Correction.join_smooth (hb : IsEmbedding b) (hi : b ∘ innerDisk = T.disk i)
    (ho : b ∘ outerDisk = tube T i ∘ G.F)
    (z : Handle k 0) (hz : ‖z.1.val‖ = 1/2) :
    matchesAt (handlePlots k 0) (tests A) b z := by
  let O := {z : Handle k 0 | 2*‖z.1.val‖ < 1+G.width}
  have op : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have mem : z ∈ O := by unfold O; simp only [mem_ofPred_eq]; linarith [G.pos]
  let P : Plots O := fun s f x => handlePlots k 0 s (Subtype.val ∘ f) x
  let a : O → E.U := fun y => ⟨_,(G.join hi ho y.val y.property).choose⟩
  have eq : b ∘ (Subtype.val : O → _) = E.j ∘ a :=
    funext fun y => (G.join hi ho y.val y.property).choose_spec
  have m (y : O) : matchesAt P (handlePlots k 0) Subtype.val y :=
    fun _ _ _ _ _ => Iff.rfl
  refine throughPatch IsEmbedding.subtypeVal m hb handleLocal handleCont ⟨z,mem⟩ ?_ ?_
  · rw [Subtype.range_val]; exact op.mem_nhds mem
  rw [eq]
  intro n s f x _
  refine Iff.trans ?_ (E.prod.2 _ n s (a ∘ f) x rfl)
  let l := fun p : V k × V 0 => (2:ℝ) • p.1
  let u := fun v : V k => ((1/2:ℝ) • v,(0 : V 0))
  have dl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have du : ContDiff ℝ ∞ u := by unfold u; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dl.contDiffOn
  · intro h
    obtain ⟨U,o,m,g,hg,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) du.contDiffOn
    refine ⟨U,o,m,g,hg,e.trans (Eventually.of_forall fun y => Prod.ext ?_ (Subsingleton.elim _ _))⟩
    change (1/2:ℝ) • (2:ℝ) • (f y).val.1.val = (f y).val.1.val
    rw [smul_smul]; norm_num


lemma regular_map [T2Space X] (C : AttachmentCharts T) (i : Fin m)
    (E : Extension T i) :
    ∃ b : Handle k 0 → X, IsEmbedding b ∧ range b = component T i ∧
      (∀ w, b (wall w) = T.cyl (T.foot i w,0)) ∧
      (∀ p, p.1.val = 0 → b p = T.disk i p) ∧
      ∀ z, matchesAt (handlePlots k 0) (tests A) b z := by
  obtain ⟨G⟩ := E.correct C
  obtain ⟨b,hb,im,hi,ho⟩ := G.glue
  refine ⟨b,hb,im,?_,?_,?_⟩
  · intro w
    have e : wall w = outerDisk (w,0) :=
      Prod.ext (Subtype.ext (by simp [wall,outerDisk])) rfl
    rw [e]
    exact (congrFun ho (w,0)).trans (congrArg (tube T i) (G.bottom w))
  · intro p hp
    have e : p = innerDisk p := Prod.ext (Subtype.ext (by simp [innerDisk,hp])) rfl
    exact (congrArg b e).trans (congrFun hi p)
  · intro z
    by_cases h : ‖z.1.val‖ = 1/2
    · exact G.join_smooth hb hi ho z h
    exact smooth_halves C hb hi (by rw [ho]; exact G.smooth) z h

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.TopIndex

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set SmoothManifolds.CornerData
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {d k q m : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}

theorem Trace.reflect_top (T : Trace (cornerAtlas W) S k q m)
    (hq : q = 0) (hT : Rounded T)
    (depth : ∀ {x}, x ∈ T.region → x ∉ T.low → x ∉ T.high → x ∉ S →
      x ∈ Interior.locus W) : T.Reflected := by
  subst q
  letI := W.hausdorff
  obtain ⟨C⟩ := hT
  have extn (i : Fin m) : Nonempty (Trace.TopIndex.Extension T i) := by
    have hi (p : Handle k 0) : T.disk i p ∈ Interior.locus W := by
      obtain ⟨a,b,c,e⟩ := Trace.TopIndex.disk_inside T i p
      exact depth a b c e
    obtain ⟨U,o,inc,j,prod,eq⟩ := Trace.TopIndex.cap_extension C i hi
    exact ⟨⟨U,o,inc,j,prod,eq⟩⟩
  choose b emb im edge center reg using
    fun i => Trace.TopIndex.regular_map C i (Classical.choice (extn i))
  let B : Trace.TopIndex.Ball T := ⟨b,emb,im,edge,center⟩
  exact Trace.TopIndex.reflected B C reg

theorem Sided.reflect_caps (p : Sided W L U S c) (hp : SmoothSided p)
    (i : Fin (d+2)) (_hk : 0 < i.val) (_hm : 0 < c i.val) (hq : d+1-i.val = 0) :
    (p.trace i).Reflected :=
  (p.trace i).reflect_top hq (hp.1.2.1 i) (fun h => p.trace_depth i h)

end IndexGeometry.TOP08.HandleBlockGeometry
