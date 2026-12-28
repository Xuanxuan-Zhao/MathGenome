import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRestrict
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_9
import Mathlib.Analysis.Convex.PartitionOfUnity

namespace JointTopology.SRestrict
open SmoothManifolds Whitney Control Set TubeData RestrictContracts Filter Bundle
open scoped Topology
noncomputable section
universe u v w z t

theorem memAmbient {M : Type u} {X : Set M} {P : Type t} (f : X → P)
    (B : Set P) (x : X) : x.val ∈ ambient f B ↔ f x ∈ B := by
  simp [ambient]

theorem base : RestrictContracts.base.{u,t} := by
  intro M _ X P _ f B hX hf hB
  refine ⟨(hX.isClosedEmbedding_subtypeVal.isClosedMap _
    (hB.preimage hf).isClosed_compl).isOpen_compl, ?_,
    hX.preimage continuous_subtype_val, hf.restrictPreimage, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,(memAmbient f B ⟨x,hx⟩).mp hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(memAmbient f B y).mpr hy⟩
  intro hp K hK
  rw [Subtype.isCompact_iff]
  convert hp _ (hK.image continuous_subtype_val) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,e⟩
    let z : ↥(f ⁻¹' B) := ⟨x,show f x ∈ B from e ▸ y.property⟩
    refine ⟨z,?_,rfl⟩
    change B.restrictPreimage f z ∈ K
    rw [show B.restrictPreimage f z = y from Subtype.ext e.symm]
    exact hy

theorem pieces : RestrictContracts.pieces.{u,v} := by
  intro n k M _ S X ι D V ho A
  refine ⟨?_,fun i j hij => (D.disjoint hij).mono inter_subset_right inter_subset_right,
    ?_,fun i => ⟨ho.isLocallyClosed.inter (D.piece i).locallyClosed,
      ho.preimage continuous_subtype_val⟩,?_⟩
  · simp only [A, ← inter_iUnion, D.cover]
  · let g : ↥(V ∩ X) → X := fun x => ⟨x.val,x.property.2⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    exact (D.locallyFinite.preimage_continuous hg).subset fun i x hx => hx.2
  rintro i j hij ⟨x,hx,hxX,hcl⟩
  have inc : Incident X (D.piece i) (D.piece j) := by
    refine ⟨fun e => Set.disjoint_left.mp (D.disjoint hij) hx.2 (e ▸ hx.2),
      x,hx.2,hxX.2,closure_mono inter_subset_right hcl⟩
  obtain ⟨h,d⟩ := D.frontier i j inc
  refine ⟨inc,?_,d,fun hw a _ => hw i j inc a⟩
  rintro y ⟨hv,hy⟩
  obtain ⟨⟨hX,hc⟩,hne⟩ := h hy
  exact ⟨⟨⟨hv,hX⟩,ho.inter_closure ⟨hv,hc⟩⟩,fun h' => hne h'.2⟩

theorem finite : RestrictContracts.finite.{u,v,t} := by
  intro n k M _ S X ι P _ D f B hp hB
  apply (D.locallyFinite.finite_nonempty_inter_compact (hp _ hB)).subset
  rintro i ⟨x,hv,hx⟩
  let y := inclusion D i ⟨x,hx⟩
  exact ⟨y,hx,subset_closure ((memAmbient f B y).mp hv)⟩

open STubeShrink
theorem openBaseDisk {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : BundleMetricData.SmoothFiberMetric B)
    (C : Set A) (hc : IsOpen C) (U : Set (TotalSpace (Euclidean r) E))
    (ho : IsOpen U) (hz : ∀ x ∈ C, ⟨x,0⟩ ∈ U) :
    ∃ s : A → ℝ, ContinuousOn s C ∧ (∀ x ∈ C, 0 < s x) ∧
      IsOpen (disk g s) ∧ disk g s ⊆ U ∧ ∀ p ∈ disk g s, p.proj ∈ C := by
  classical
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let F := fun x : C => {d : ℝ | 0 < d ∧
    ∀ p : TotalSpace (Euclidean r) E, p.proj = x.val → normSq g p ≤ d^2 → p ∈ U}
  have cv (x : C) : Convex ℝ (F x) := by
    apply Set.OrdConnected.convex
    constructor
    intro a ha b hb c h
    refine ⟨ha.1.trans_le h.1,fun p e hp => hb.2 p e (hp.trans ?_)⟩
    exact pow_le_pow_left₀ (ha.1.trans_le h.1).le h.2 _
  have loc (x : C) : ∃ d : ℝ, ∀ᶠ y in 𝓝 x, d ∈ F y := by
    obtain ⟨V,hV,hx,d,hd,hh⟩ := smallAt g U ho x.val (hz _ x.property)
    refine ⟨d,?_⟩
    filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hx] with y hy
    exact ⟨hd,fun p e => hh p (e.symm ▸ (show y.val ∈ V from hy))⟩
  let := hc.locallyCompactSpace
  obtain ⟨q,hq⟩ := exists_continuous_forall_mem_convex_of_local_const cv loc
  let s : A → ℝ := fun x => if h : x ∈ C then q ⟨x,h⟩ else 0
  have cs : ContinuousOn s C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact q.continuous.congr (fun x => by simp [s,x.property])
  have pos (x) (hx : x ∈ C) : 0 < s x := by
    simpa [s,hx] using (hq ⟨x,hx⟩).1
  have ctr : ∀ p ∈ disk g s, p.proj ∈ C := by
    rintro ⟨x,v⟩ hv
    change x ∈ C
    by_contra hn
    change g.form x v v < (s x)^2 at hv
    simp only [s,dite_eq_right hn,zero_pow (by decide : 2 ≠ 0)] at hv
    by_cases e : v = 0
    · simp [e] at hv
    exact (g.positive x v e).asymm hv
  refine ⟨s,cs,pos,isOpen_iff_mem_nhds.mpr ?_,?_,ctr⟩
  · intro p hp
    have c := (cs.continuousAt (hc.mem_nhds (ctr p hp))).comp
      ((projCont B).continuousAt (x := p))
    exact (normCont g).continuousAt.eventually_lt (c.pow 2) hp
  · intro p hp
    have h := ctr p hp
    apply (hq ⟨_,h⟩).2 p rfl
    change normSq g p < (s p.proj)^2 at hp
    simpa only [s,dite_eq_left h] using hp.le

theorem disks : RestrictContracts.disks.{u,w,z} := by
  intro n k M _ S A T V ho
  let t := T.tube
  let C := {x : A.carrier | x.val ∈ V}
  have hc : IsOpen C := ho.preimage continuous_subtype_val
  let U := (fun p : disk T.metric t.radius => (t.chart p).val) ⁻¹' V
  have hu : IsOpen U := ho.preimage (continuous_subtype_val.comp t.chart.continuous)
  have hz (x : A.carrier) : (⟨x,0⟩ : TotalSpace (Euclidean T.rank) T.E)
      ∈ disk T.metric t.radius := by
    change T.metric.form x 0 0 < (t.radius x)^2
    rw [map_zero]
    exact pow_pos (t.positive x) _
  obtain ⟨s,cs,pos,hs,sub,ctr⟩ := openBaseDisk T.metric C hc _
    (t.open_disk.isOpenMap_subtype_val U hu) (fun x hx =>
      ⟨⟨_,hz x⟩,show (t.chart ⟨_,hz x⟩).val ∈ V by rw [t.zero]; exact hx,rfl⟩)
  let R := (fun y : t.domain => (t.chart.symm y).val) ⁻¹' disk T.metric s
  have hr : IsOpen R := hs.preimage (continuous_subtype_val.comp t.chart.symm.continuous)
  refine ⟨Subtype.val '' R,s,cs,pos,hs,?_,ctr,t.open_domain.isOpenMap_subtype_val R hr,
    ?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := sub hp
    exact q.property
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨q,hq,e⟩ := sub (a := (t.chart.symm y).val) hy
    change (t.chart q).val ∈ V at hq
    rw [show q = t.chart.symm y from Subtype.ext e,t.chart.apply_symm_apply] at hq
    exact hq
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro x ⟨hv,hx⟩
    let a : A.carrier := ⟨x,hx⟩
    let p : disk T.metric t.radius := ⟨_,hz a⟩
    refine ⟨t.chart p,?_,t.zero a (hz a)⟩
    change (t.chart.symm (t.chart p)).val ∈ disk T.metric s
    rw [t.chart.symm_apply_apply]
    change T.metric.form a 0 0 < (s a)^2
    rw [map_zero]
    exact pow_pos (pos a hv) _
  · intro y
    constructor
    · rintro ⟨x,hx,e⟩
      exact (show x = y from Subtype.ext e) ▸ (show x ∈ R from hx)
    exact fun h => ⟨y,h,rfl⟩

theorem controls : RestrictContracts.controls.{u,v,w,z,t} := by
  intro n k M _ S X ι P _ D T f B hX hf hB h V A
  have ho : IsOpen V := (base f B hX hf hB).1
  choose W hw using fun i hi => disks (T i hi) V ho
  have sub (i) (hi) : W i hi ⊆ (T i hi).tube.domain := by
    obtain ⟨_,_,_,_,_,_,_,_,h',_⟩ := hw i hi
    exact h'
  have inside (i) (hi) : W i hi ⊆ V := by
    obtain ⟨_,_,_,_,_,_,_,h',_⟩ := hw i hi
    exact h'
  refine ⟨W,hw,?_,?_,?_⟩
  · intro i hi j hij x hx
    have hd := sub i hi hx
    obtain ⟨inc,der⟩ := h.1 i hi j hij x hd
    refine ⟨hd,?_,der⟩
    let y := (T i hi).tube.pi ⟨x.val,hd⟩
    have hy : y.val ∈ V := by
      obtain ⟨s,_,_,_,_,ctr,_,_,_,_,eq⟩ := hw i hi
      exact ctr _ ((eq ⟨_,hd⟩).mp hx)
    have front := ((D.frontier i j inc).1 y.property).1
    exact ⟨y.val,⟨hy,y.property⟩,⟨hy,front.1⟩,ho.inter_closure ⟨hy,front.2⟩⟩
  · intro i hi x hx
    exact ⟨sub i hi hx,(memAmbient f B x).mp (inside i hi hx),h.2.1 i hi x _⟩
  · intro i hi j hj hij meet x ha hb
    have inc := ((pieces D V ho).2.2.2.2 i j hij meet).1
    refine ⟨sub i hi ha,sub j hj hb,fun hp => ⟨sub i hi hp,?_⟩⟩
    exact h.2.2 i hi j hj inc x _ _ _

end
end JointTopology.SRestrict
