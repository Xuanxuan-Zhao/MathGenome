import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRelativeJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBaire
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_2
import Mathlib.Topology.LocallyClosed

namespace JointTopology.DRelativeJets
open SmoothManifolds JetAtlas JetFamily DJetAtlas DJetFamily DJetTest RelativeJets
  Filter Topology Set MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
variable {m n l q : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v} {Y : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {S : Manifold m a M} {T : Manifold n b N} {A : Manifold l c Y}
  {C : Set M} {h : M → N}
  {X : Type*} [TopologicalSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → SmoothMaps S T} {p : E}
local instance smoothSpace : TopologicalSpace (SmoothMaps S T) := smoothTopology S T

def Generic (P : X → Prop) := IsGδ {x | P x} ∧ Dense {x | P x}

theorem allGen [BaireSpace X] {ι : Type*} [Countable ι] {P : ι → X → Prop}
    (hp : ∀ i, Generic (P i)) : Generic fun x => ∀ i, P i x := by
  unfold Generic
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact ⟨IsGδ.iInter fun i => (hp i).1,dense_iInter_of_Gδ (fun i => (hp i).1) fun i => (hp i).2⟩

theorem bothGen [BaireSpace X] {P Q : X → Prop} (hp : Generic P) (hq : Generic Q) :
    Generic fun x => P x ∧ Q x :=
  ⟨hp.1.inter hq.1,Dense.inter_of_Gδ hp.1 hq.1 hp.2 hq.2⟩

def Small (P : E → X → Prop) (p : E) (x : X) :=
  ∃ bad : Set (Euclidean (Module.finrank ℝ E)), volume bad = 0 ∧
    ∀ᶠ z : E × X in 𝓝 (p,x), P z.1 z.2 → coord E z.1 ∈ bad

theorem small_of_eq {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {P : E → X → Prop} {x : X} {b : X → B} {H : E × B → V}
    (dim : Module.finrank ℝ B < Module.finrank ℝ V) (hb : ContinuousAt b x)
    (hh : Local H (p,b x)) (hs : Function.Surjective (fderiv ℝ H (p,b x)))
    (hx : P p x) (he : ∀ᶠ z : E × X in 𝓝 (p,x), P z.1 z.2 → H (z.1,b z.2) = 0) :
    Small P p x := by
  obtain ⟨bad,hbad,hw⟩ := slice_null hh (he.self_of_nhds hx) hs
  have ht : ContinuousAt (fun z : E × X => (z.1,b z.2)) (p,x) :=
    continuousAt_fst.prodMk (hb.comp continuousAt_snd)
  refine ⟨bad,hbad,?_⟩
  filter_upwards [ht.eventually hw,he] with z hz he' hp
  by_contra hn
  exact dim.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (fun t => H (z.1,t)) (b z.2)).toLinearMap) (hz (he' hp) hn).2)

theorem frequent [SecondCountableTopology X] {P : E → X → Prop} {R : ℝ} (hr : 0 < R)
    (hs : ∀ p ∈ Metric.ball 0 R, ∀ x, P p x → Small P p x) :
    ∃ᶠ p in 𝓝 0, ∀ x, ¬ P p x := by
  let := finite_second E
  let D : Set (E × X) := {z | z.1 ∈ Metric.ball 0 R ∧ P z.1 z.2}
  let bad := (coord E ∘ Prod.fst) '' D
  have hb : volume bad = 0 := by
    apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain ⟨B,hB,hb⟩ := hs p hp x hx
    obtain ⟨W,hw,hw',ha⟩ := mem_nhds_iff.mp hb
    refine ⟨W,hw',ha,measure_mono_null ?_ hB⟩
    rintro _ ⟨z,⟨⟨_,hi⟩,hzW⟩,rfl⟩
    exact hw hzW hi
  by_contra! hn
  have hm : bad ∈ 𝓝 (coord E 0) := by
    change bad ∈ 𝓝 ((coord E).toHomeomorph 0)
    rw [← (coord E).toHomeomorph.map_nhds_eq 0]
    apply mem_map.mpr
    filter_upwards [hn,Metric.ball_mem_nhds (0:E) hr] with p hp hR
    obtain ⟨x,hx⟩ := hp
    exact ⟨(p,x),⟨hR,hx⟩,rfl⟩
  exact (volume.measure_pos_of_mem_nhds hm).ne' hb

theorem tests [SecondCountableTopology X] [BaireSpace (Fixed S T C h)]
    (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hc : IsClosed C)
    (hq : 1 ≤ q) (mark : X → Marked M q) (hm : Continuous mark)
    {U : Set X} (hu : IsSigmaCompact U)
    (hi : ∀ x ∈ U, Function.Injective (mark x).1 ∧ (mark x).1 (mark x).2 ∉ C)
    (P : SmoothMaps S T → X → Prop)
    (ho : IsClosed {z : SmoothMaps S T × X | P z.1 z.2})
    (hs : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : E → SmoothMaps S T} {p : E} {x : X},
      (∀ y, SmoothAt S T (fun t => (F t).val) p y) → x ∈ U →
      Block 1 F p (mark x).1 (mark x).2 → P (F p) x → Small (fun t => P (F t)) p x) :
    Generic fun f : Fixed S T C h => ∀ x ∈ U, ¬ P f.val x := by
  obtain ⟨K,hK,rfl⟩ := hu
  simp only [mem_iUnion,forall_exists_index]
  simp_rw [show ∀ f : Fixed S T C h, (∀ x i, x ∈ K i → ¬ P f.val x) ↔
    ∀ i x, x ∈ K i → ¬ P f.val x from fun _ => forall_comm]
  apply allGen
  intro i
  constructor
  · apply IsOpen.isGδ
    apply IsOpen.preimage (f := (Subtype.val : Fixed S T C h → SmoothMaps S T)) continuous_subtype_val
      (t := {f | ∀ x ∈ K i, ¬ P f x})
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    exact tube (P := fun g x => ¬ P g x) (hK i) fun x hx =>
      ho.isOpen_compl.eventually_mem (show (f,x) ∈ _ from hf x hx)
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨f,hf⟩
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hw
  have hk := subset_iUnion K i
  obtain ⟨E,ie,je,fe,F,R,B,ht,_,hb,hb'⟩ := relative hS hT hq 1 f.val C hc
    (mark '' K i) ((hK i).image hm) (by rintro _ ⟨x,hx,rfl⟩; exact hi x (hk hx))
  have fr : ∃ᶠ p in 𝓝 0, ∀ x, ¬ (x ∈ K i ∧ P (F p) x) := by
    apply frequent ht.1
    rintro p hp x ⟨hx,hpx⟩
    obtain ⟨D,hd,he⟩ := hs (F := F) (ht.2.2.1 p hp) (hk hx)
      ((hb' _ (hb (mem_image_of_mem mark hx))).2.2 p hp) hpx
    exact ⟨D,hd,he.mono fun _ hz h => hz h.2⟩
  have hv0 : F 0 ∈ V := ht.2.1.symm ▸ (show f.val ∈ V from hf)
  have lim := family_limit (F := F) (ht.2.2.1 0 (Metric.mem_ball_self ht.1))
  obtain ⟨p,hp,hv',hp'⟩ := (fr.and_eventually ((lim.eventually (hv.eventually_mem hv0)).and
    (Metric.ball_mem_nhds _ ht.1))).exists
  obtain ⟨D,_,hd,he⟩ := ht.2.2.2
  have heq : EqOn (F p).val h C := fun x hx =>
    (he p hp' x (fun h => disjoint_left.mp hd h hx)).trans (f.property hx)
  exact ⟨⟨F p,heq⟩,hv',fun x hx h => hp x ⟨hx,h⟩⟩

omit [FiniteDimensional ℝ E] in
theorem moving (hS : IsBoundaryless S) (hf : ∀ y, SmoothAt S T (fun t => (F t).val) p y)
    {x : Fin q → M} {i : Fin q} (hb : Block 1 F p x i) :
    ∃ (c : Chart S) (d : Chart T) (J : E × Euclidean m → Vertical m n 1)
      (L : Vertical m n 1 →L[ℝ] E),
      Local J (p,(c.val (x i)).val) ∧
      Function.Surjective ((fderiv ℝ (fun t => J (t,(c.val (x i)).val)) p).comp L) ∧
      (∀ᶠ z : E × M in 𝓝 (p,x i), HasJetCoordinates c.val d.val (jetExtension 1 (F z.1) z.2)
        ((c.val z.2).val,J (z.1,(c.val z.2).val))) ∧
      ∀ j, j ≠ i → ∀ᶠ t in 𝓝 0, (F (p + L t)).val (x j) = (F p).val (x j) := by
  obtain ⟨H,L,⟨c,d,h⟩,_,hs,he⟩ := hb
  obtain ⟨J,hJ,ej⟩ := family_coordinates (F := F) hS 1 (hf (x i)) c d
    h.self_of_nhds.2.2.1 h.self_of_nhds.2.2.2.1
  have eq : (fun t => J (t,(c.val (x i)).val)) =ᶠ[𝓝 p] H := by
    have ht : ContinuousAt (fun t : E => (t,x i)) p := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually ej,h] with t ht' h'
    exact congrArg Prod.snd (coord_unique (c := c) (d := d) ht' h')
  rw [← eq.fderiv_eq] at hs
  refine ⟨c,d,J,L,hJ,hs,ej,fun j hj => ?_⟩
  have ht : ContinuousAt (fun t : Vertical m n 1 => (t,x j)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  exact ht.eventually (he j hj)

theorem rankSmall (hS : IsBoundaryless S) (hf : ∀ y, SmoothAt S T (fun t => (F t).val) p y)
    {x : M} (hb : Block 1 F p (fun _ : Fin 1 => x) 0)
    {k : ℕ} (dim : m < (m-k)*(n-k)) {Z : Set (Jet S T 1)} (hz : Z ⊆ RankJets.locus S T k)
    (hx : jetExtension 1 (F p) x ∈ Z) :
    Small (fun t y => jetExtension 1 (F t) y ∈ Z) p x := by
  obtain ⟨c,d,J,L,hJ,hs,ej,_⟩ := moving hS hf hb
  let b := fun y => (c.val y).val
  let G := fun z : E × Euclidean m => (z.2,J z)
  have hg : Local G (p,b x) := (local_of_smooth contDiff_snd).pair hJ
  have sg : Function.Surjective (fderiv ℝ G (p,b x)) :=
    total_onto (hJ.atPoint.differentiableAt (by simp)) (Function.Surjective.of_comp (g := L) hs)
  have hr : RankJets.rank (G (p,b x)) = k :=
    (RankJets.locus_iff hS k c d _ _ ej.self_of_nhds).mp (hz hx)
  have cod := RankJets.coordinate_codim (G (p,b x))
  rw [hr] at cod
  obtain ⟨V,_,_,_,hv,D,hd,sd,ed⟩ := cod
  have ht : ContinuousAt b x := continuous_subtype_val.continuousAt.comp
    (c.val.continuousAt ej.self_of_nhds.2.2.1)
  have hd' : Local D (G (p,b x)) := hd
  apply small_of_eq (H := D ∘ G) (by simpa [hv,Euclidean] using dim) ht
    (Local.compose hd' hg) _ hx
  · have hi : ContinuousAt (fun z : E × M => G (z.1,b z.2)) (p,x) :=
      hg.atPoint.continuousAt.comp (x := (p,x)) (f := fun z : E × M => (z.1,b z.2)) (continuousAt_fst.prodMk (ht.comp' (g := b) (f := Prod.snd) continuousAt_snd))
    filter_upwards [hi.eventually ed,ej] with z hd'' he h
    exact hd''.mp ((RankJets.locus_iff hS k c d _ _ he).mp (hz h))
  · rw [fderiv_comp _ (hd'.atPoint.differentiableAt (by simp))
      (hg.atPoint.differentiableAt (by simp))]
    exact sd.comp sg

theorem jetCont {r : ℕ} [TopologicalSpace (Jet S T r)]
    {e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)}
    (hS : IsBoundaryless S) (he : JetTest.Compatible e) :
    Continuous (fun z : SmoothMaps S T × M => jetExtension r z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  have ht : ContinuousAt (fun z : SmoothMaps S T × M => (z.1,fun _ : Fin 1 => z.2)) (f,x) :=
    continuousAt_fst.prodMk (continuousAt_pi.mpr fun _ => continuousAt_snd)
  exact (continuous_apply (0 : Fin 1)).continuousAt.comp ((jets_cont (f := f) (X := fun _ : Fin 1 => x) hS he).comp (f := fun z : SmoothMaps S T × M => (z.1,fun _ : Fin 1 => z.2)) ht)

theorem agreement : agreementType.{u,v} := by
  intro m n a b M N _ _ S T hS hT C f g he r
  obtain ⟨t,_,ht,_,_,_,e,_,hc,_⟩ := atlasLaw S T hS hT r
  have hj := jetCont (e := e) hS hc
  apply EqOn.closure _ (hj.comp (continuous_const.prodMk continuous_id))
    (hj.comp (continuous_const.prodMk continuous_id))
  intro x hx
  exact congrArg (fun z => (⟨x,z⟩ : Jet S T r))
    (Jets.jet_eq_of_same_germ r ⟨_,f.property x⟩ ⟨_,g.property x⟩
      (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)))

theorem sigmaOpen [SecondCountableTopology X] [LocallyCompactSpace X] {U : Set X}
    (ho : IsOpen U) : IsSigmaCompact U := by
  let := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

theorem sigmaRank [TopologicalSpace (Jet S T 1)] [T2Space (Jet S T 1)]
    [SecondCountableTopology (Jet S T 1)] [FiniteDimensional ℝ (JetCoordinates m n 1)]
    {e : Index S T → OpenPartialHomeomorph (Jet S T 1) (JetCoordinates m n 1)}
    (hS : IsBoundaryless S) (he : JetTest.Compatible e)
    (cover : ∀ z, ∃ i, z ∈ (e i).source) (k : ℕ) :
    IsSigmaCompact (RankJets.locus S T k) := by
  let : WeaklyLocallyCompactSpace (Jet S T 1) := by
    constructor
    intro z
    obtain ⟨i,hi⟩ := cover z
    obtain ⟨K,hk,hz,hsub⟩ := exists_compact_subset (e i).open_target ((e i).map_source hi)
    refine ⟨(e i).symm '' K,hk.image_of_continuousOn ((e i).continuousOn_symm.mono hsub),?_⟩
    filter_upwards [(e i).open_source.mem_nhds hi,
      (e i).continuousAt hi (mem_interior_iff_mem_nhds.mp hz)] with y hy hy'
    exact ⟨_,hy',(e i).left_inv hy⟩
  have hl : IsLocallyClosed (RankJets.locus S T k) := by
    apply isLocallyClosed_iff_isLocallyClosedAt.mpr
    intro z hz
    obtain ⟨i,hi⟩ := cover z
    have hr := (RankJets.locus_iff hS k i.1 i.2 z _ (((he i).2.2 _ _).mpr ⟨hi,rfl⟩)).mp hz
    have hd := RankJets.coordinate_codim (e i z)
    rw [hr] at hd
    obtain ⟨V,_,_,_,_,D,⟨U,hu,hz',hD⟩,_,heq⟩ := hd
    obtain ⟨K,hk,hzK,hsub⟩ := exists_compact_subset
      (hu.inter (e i).open_target) (show e i z ∈ _ from ⟨hz',(e i).map_source hi⟩)
    let Z := {w : K | D w.val = 0}
    have hZ : IsClosed Z := isClosed_eq
      ((hD.continuousOn.mono (hsub.trans inter_subset_left)).domRestrict) continuous_const
    have := isCompact_iff_compactSpace.mp hk
    have hh : Continuous (fun w : K => (e i).symm w.val) :=
      ((e i).continuousOn_symm.mono (hsub.trans inter_subset_right)).domRestrict
    apply isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    refine ⟨_,(hZ.isCompact.image hh).isClosed,?_⟩
    filter_upwards [(e i).open_source.mem_nhds hi,
      (e i).continuousAt hi (mem_interior_iff_mem_nhds.mp hzK),
      ((e i).continuousAt hi).eventually heq] with y hy hyK hy'
    apply propext
    rw [RankJets.locus_iff hS k i.1 i.2 y _ (((he i).2.2 _ _).mpr ⟨hy,rfl⟩)]
    change _ ↔ ∃ w : K, w ∈ Z ∧ (e i).symm w.val = y
    constructor
    · exact fun h => ⟨⟨_,hyK⟩,hy'.mp h,(e i).left_inv hy⟩
    · rintro ⟨w,hw,rfl⟩
      apply hy'.mpr
      rw [(e i).right_inv (hsub w.property).2]
      exact hw
  let := hl.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

def oneMark (x : M) : Marked M 1 := (fun _ => x,0)

theorem ranks [BaireSpace (Fixed S T C h)] (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (hc : IsClosed C) (k : ℕ) (dim : m < (m-k)*(n-k)) :
    Generic fun f : Fixed S T C h => ∀ x ∉ C, jetExtension 1 f.val x ∉ RankJets.locus S T k := by
  let := S.topologicalManifold.secondCountable
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨t,fd,ht,sc,_,_,e,cover,he,_⟩ := atlasLaw S T hS hT 1
  obtain ⟨Z,hZ,eq⟩ := sigmaRank (e := e) hS he cover k
  have gen : ∀ i, Generic fun f : Fixed S T C h => ∀ x ∈ Cᶜ, jetExtension 1 f.val x ∉ Z i := by
    intro i
    apply tests hS hT hc (q := 1) le_rfl oneMark
      ((continuous_pi fun _ => continuous_id).prodMk continuous_const) (sigmaOpen hc.isOpen_compl)
      (fun x hx => ⟨Function.injective_of_subsingleton _,hx⟩)
      (fun f x => jetExtension 1 f x ∈ Z i) ((hZ i).isClosed.preimage (jetCont (e := e) hS he))
    exact fun hf _ hb hx => rankSmall hS hf hb dim (eq ▸ subset_iUnion Z i) hx
  have hg := allGen gen
  convert hg using 1
  funext f
  rw [← eq]
  simp only [mem_iUnion,not_exists,mem_compl_iff]
  exact propext ⟨fun a i x hx => a x hx i,fun a x hx i => a i x hx⟩

omit [FiniteDimensional ℝ E] in
theorem diffOnto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : V →L[ℝ] Euclidean n) (hπ : Function.Surjective π) {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : B} {H : E × B → Euclidean n} {J : E → V} {L : V →L[ℝ] E}
    {v : Euclidean n} (hh : Local H (p,u)) (hj : DifferentiableAt ℝ J p)
    (hs : Function.Surjective ((fderiv ℝ J p).comp L))
    (he : ∀ᶠ t in 𝓝 0, H (p + L t,u) = π (J (p + L t)) - v) :
    Function.Surjective (fderiv ℝ H (p,u)) := by
  have hi : HasFDerivAt (fun t => (p + L t,u)) (L.prod (0 : V →L[ℝ] B)) 0 := by
    have h1 : HasFDerivAt (fun t => p + L t) L 0 := HasFDerivAt.const_add (𝕜 := ℝ) (f := ⇑L) (x := (0 : V)) p L.hasFDerivAt
    exact h1.prodMk (hasFDerivAt_const (𝕜 := ℝ) u (0 : V))
  have hd : HasFDerivAt H (fderiv ℝ H (p,u)) (p + L 0,u) := by
    simpa using (hh.atPoint.differentiableAt (by simp)).hasFDerivAt
  have hJ := derivative_direction hj L
  have hh1 := (π.hasFDerivAt.comp (f := fun t => J (p + L t)) 0 hJ).sub_const v
  have eq := (hd.comp (f := fun t => (p + L t,u)) 0 hi).unique
    (hh1.congr_of_eventuallyEq he)
  intro w
  obtain ⟨a,rfl⟩ := hπ w
  obtain ⟨t,ht⟩ := hs a
  exact ⟨(L t,0),(DFunLike.congr_fun eq t).trans (congrArg π ht)⟩

theorem pairSmall {Y : Type*} [TopologicalSpace Y] {x : M} {y : Y}
    {g : E → Y → N} (hS : IsBoundaryless S) (dim : m + l < n)
    (hf : ∀ z, SmoothAt S T (fun t => (F t).val) p z)
    {w : Fin q → M} {i : Fin q} (hw : w i = x) (hb : Block 1 F p w i)
    (hg : ∀ d : Chart T, g p y ∈ d.val.source →
      ∃ (b : Y → Euclidean l) (G : E × Euclidean l → Euclidean n),
        ContinuousAt b y ∧ Local G (p,b y) ∧
        ∀ᶠ z : E × Y in 𝓝 (p,y), G (z.1,b z.2) = (d.val (g z.1 z.2)).val)
    (hfix : ∀ L : Vertical m n 1 →L[ℝ] E,
      (∀ j, j ≠ i → ∀ᶠ t in 𝓝 0, (F (p + L t)).val (w j) = (F p).val (w j)) →
      ∀ᶠ t in 𝓝 0, g (p + L t) y = g p y)
    (hx : (F p).val x = g p y) :
    Small (fun t z => (F t).val z.1 = g t z.2) p (x,y) := by
  obtain ⟨c,d,J,L,hJ,hs,ej,ef⟩ := moving hS hf hb
  rw [hw] at hJ hs ej
  have hy : g p y ∈ d.val.source := hx ▸ (show (F p).val x ∈ d.val.source from ej.self_of_nhds.2.2.2.1)
  obtain ⟨b,G,hb',hG,eg⟩ := hg d hy
  let a := fun x => (c.val x).val
  let B := Euclidean m × Euclidean l
  let H := fun z : E × B => (J (z.1,z.2.1)).1 - G (z.1,z.2.2)
  have hh : Local H (p,(a x,b y)) := by
    have hj := Local.compose (f := fun z : E × B => (z.1,z.2.1)) (x := (p,(a x,b y))) hJ
      (local_of_smooth (contDiff_fst.prodMk contDiff_snd.fst))
    have hk := Local.compose (f := fun z : E × B => (z.1,z.2.2)) (x := (p,(a x,b y))) hG
      (local_of_smooth (contDiff_fst.prodMk contDiff_snd.snd))
    obtain ⟨U,hu,hu',hj'⟩ := hj
    obtain ⟨V,hv,hv',hk'⟩ := hk
    exact ⟨U ∩ V,hu.inter hv,⟨hu',hv'⟩,(hj'.fst.mono inter_subset_left).sub
      (hk'.mono inter_subset_right)⟩
  have hd : DifferentiableAt ℝ (fun t => J (t,a x)) p :=
    (hJ.atPoint.differentiableAt (by simp)).comp (f := fun t => (t,a x)) p
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have sur : Function.Surjective (fderiv ℝ H (p,(a x,b y))) := by
    apply diffOnto (V := Vertical m n 1) (ContinuousLinearMap.fst ℝ _ _)
      (fun w => ⟨(w,0),rfl⟩) (v := (d.val (g p y)).val) hh hd hs
    have ht : Tendsto (fun t => (p + L t,y)) (𝓝 0) (𝓝 (p,y)) := by
      simpa using (((continuous_const (y := p)).add L.continuous).prodMk
        (continuous_const (y := y))).tendsto 0
    filter_upwards [ht.eventually eg,hfix L ef] with t ht' he
    change G (p + L t,b y) = (d.val (g (p + L t) y)).val at ht'
    simp only [H,ht',he]
    rfl
  have ha : ContinuousAt a x := continuous_subtype_val.continuousAt.comp
    (c.val.continuousAt ej.self_of_nhds.2.2.1)
  have hc : ContinuousAt (fun z : M × Y => (a z.1,b z.2)) (x,y) :=
    (ha.comp' (g := a) (f := Prod.fst) (x := (x,y)) continuousAt_fst).prodMk (hb'.comp' (g := b) (f := Prod.snd) (x := (x,y)) continuousAt_snd)
  apply small_of_eq (H := H) (by simpa [B,Module.finrank_prod,Euclidean] using dim) hc hh sur hx
  have h1 : ContinuousAt (fun z : E × M × Y => (z.1,z.2.1)) (p,x,y) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  have h2 : ContinuousAt (fun z : E × M × Y => (z.1,z.2.2)) (p,x,y) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  filter_upwards [h1.eventually ej,h2.eventually eg] with z hz hz' he
  apply sub_eq_zero.mpr
  exact hz.2.2.2.2.2.1.trans ((congrArg (fun w => (d.val w).val) he).trans hz'.symm)

section Comparisons
variable [BaireSpace (Fixed S T C h)]

theorem outside [SecondCountableTopology Y] [LocallyCompactSpace Y]
    (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hc : IsClosed C)
    (g : Y → N) (hg : Continuous g) (dim : m + l < n)
    (hg' : ∀ y, ∀ d : Chart T, g y ∈ d.val.source →
      ∃ (b : Y → Euclidean l) (G : Euclidean l → Euclidean n),
        ContinuousAt b y ∧ Local G (b y) ∧
        ∀ᶠ z in 𝓝 y, G (b z) = (d.val (g z)).val) :
    Generic fun f : Fixed S T C h => ∀ x ∉ C, ∀ y, f.val.val x ≠ g y := by
  let := S.topologicalManifold.secondCountable
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let := T.topologicalManifold.hausdorff
  have hg0 : Generic fun f : Fixed S T C h => ∀ z ∈ (Prod.fst ⁻¹' Cᶜ : Set (M × Y)),
      ¬ f.val.val z.1 = g z.2 := by
    apply tests hS hT hc (q := 1) le_rfl (fun z : M × Y => oneMark z.1)
      ((continuous_pi fun _ => continuous_fst).prodMk continuous_const)
      (sigmaOpen (hc.isOpen_compl.preimage continuous_fst))
      (fun z hz => ⟨Function.injective_of_subsingleton _,hz⟩)
      (fun f z => f.val z.1 = g z.2)
      (isClosed_eq ((DBaire.evaluation S T).comp (continuous_fst.prodMk continuous_snd.fst))
        (hg.comp continuous_snd.snd))
    intro E _ _ _ F p z hf _ hb hx
    apply pairSmall (g := fun _ => g) (x := z.1) (y := z.2) hS dim hf rfl hb _
      (fun _ _ => Eventually.of_forall fun _ => rfl) hx
    intro d hd
    obtain ⟨b,G,hb',hG,eg⟩ := hg' z.2 d hd
    exact ⟨b,G ∘ Prod.snd,hb',Local.compose (f := Prod.snd) hG (local_of_smooth contDiff_snd),
      (continuousAt_snd (p := (p,z.2))).eventually eg⟩
  convert hg0 using 1
  funext f
  exact propext ⟨fun a z hz => a z.1 hz z.2,fun a x hx y => a (x,y) hx⟩

theorem selfTest (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hc : IsClosed C)
    (dim : m + m < n) :
    Generic fun f : Fixed S T C h => ∀ x y, x ≠ y → (x ∉ C ∨ y ∉ C) → f.val.val x ≠ f.val.val y := by
  let := S.topologicalManifold.secondCountable
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let := T.topologicalManifold.hausdorff
  let := S.topologicalManifold.hausdorff
  let U : Set (M × M) := {z | z.1 ∉ C ∧ z.1 ≠ z.2}
  have hu : IsOpen U := (hc.isOpen_compl.preimage continuous_fst).inter
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  let mark : M × M → Marked M 2 := fun z => (fun i => if i = 0 then z.1 else z.2,0)
  have hm : Continuous mark := by
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro i
    by_cases h : i = 0
    · simpa [h] using (continuous_fst : Continuous (Prod.fst : M × M → M))
    · simpa [h] using (continuous_snd : Continuous (Prod.snd : M × M → M))
  have hi : ∀ z ∈ U, Function.Injective (mark z).1 ∧ (mark z).1 (mark z).2 ∉ C := by
    intro z hz
    refine ⟨?_,hz.1⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mark,hz.2,Ne.symm hz.2]
  have hg : Generic fun f : Fixed S T C h => ∀ z ∈ U, ¬ f.val.val z.1 = f.val.val z.2 := by
    apply tests hS hT hc (by decide : 1 ≤ 2) mark hm (sigmaOpen hu) hi
      (fun f z => f.val z.1 = f.val z.2)
      (isClosed_eq ((DBaire.evaluation S T).comp (continuous_fst.prodMk continuous_snd.fst))
        ((DBaire.evaluation S T).comp (continuous_fst.prodMk continuous_snd.snd)))
    intro E _ _ _ F p z hf _ hb hx
    apply pairSmall (g := fun t => (F t).val) (x := z.1) (y := z.2) hS dim hf rfl hb _
      (fun L he => he 1 (by simp [mark])) hx
    intro d hd
    obtain ⟨c,hc',hy⟩ := S.smoothStructure.property.1.1 z.2
    obtain ⟨G,V,hv,hv',hG,eg⟩ := (hf z.2).2 ⟨c,hc'⟩ d hy hd
    exact ⟨fun y => (c y).val,G,continuous_subtype_val.continuousAt.comp (c.continuousAt hy),
      ⟨V,hv,hv',hG⟩,eg⟩
  convert hg using 1
  funext f
  apply propext
  refine ⟨fun a z hz => a _ _ hz.2 (.inl hz.1),?_⟩
  rintro a x y hxy (hx|hy)
  · exact a (x,y) ⟨hx,hxy⟩
  · exact Ne.symm (a (y,x) ⟨hy,hxy.symm⟩)
end Comparisons

theorem impGen {P : X → Prop} {D : Prop} (h : D → Generic P) :
    Generic fun x => D → P x := by
  by_cases hd : D
  · simpa [hd] using h hd
  · simp [Generic,hd,isOpen_univ.isGδ,dense_univ]

theorem avoidance : avoidanceType.{u,v,w} := by
  intro m n l a b c M N Y _ _ _ S T A hS hT _ C hc h P hp g
  let : TopologicalSpace (SmoothMaps S T) := smoothTopology S T
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Fixed S T C h) := (DBaire.fixedTests S T hS hT C h).2.1
  change Generic fun f : Fixed S T C h => RelativeJets.Good C P g f.val
  unfold RelativeJets.Good
  refine bothGen ?_ (bothGen ?_ (bothGen ?_ ?_))
  · apply allGen
    intro k
    exact impGen fun _ => impGen fun hd => ranks hS hT hc k hd
  · apply impGen
    intro dim
    have := hp.to_subtype
    have gen : ∀ z : P, Generic fun f : Fixed S T C h => ∀ x ∉ C, ∀ _ : Unit, f.val.val x ≠ z.val := by
      intro z
      apply outside (l := 0) hS hT hc (fun _ : Unit => z.val) continuous_const (by simpa)
      intro y d _
      exact ⟨fun _ => 0,fun _ => (d.val z.val).val,continuousAt_const,
        local_of_smooth contDiff_const,Eventually.of_forall fun _ => rfl⟩
    convert allGen gen using 1
    funext f
    exact propext ⟨fun a z x hx _ he => a x hx (he.symm ▸ z.property),
      fun a x hx he => a ⟨_,he⟩ x hx () rfl⟩
  · exact impGen fun hd => selfTest hS hT hc hd
  · apply impGen
    intro dim
    let := A.topologicalManifold.secondCountable
    let := TopologicalManifold.locallyCompactSpace A.topologicalManifold
    apply outside hS hT hc g.val (continuous_iff_continuousAt.mpr fun y => (g.property y).1) dim
    intro y d hd
    obtain ⟨c,hc',hy⟩ := A.smoothStructure.property.1.1 y
    obtain ⟨V,hv,hv',G,hG,eg⟩ := (g.property y).2 c hc' d.val d.property hy hd
    exact ⟨fun z => (c z).val,G,continuous_subtype_val.continuousAt.comp (c.continuousAt hy),
      ⟨V,hv,hv',hG⟩,eg⟩

end
end JointTopology.DRelativeJets
