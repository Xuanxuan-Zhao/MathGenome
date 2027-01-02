import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures SimpleSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DeckSpec SimpleMaps
open Filter Topology
open scoped unitInterval ContDiff
open Classical
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y]

theorem Tri.finiteCells (P : Tri X) : Finite (Σ n, Cell X n) := by
  have := finite_coe_iff.mpr P.finite
  apply Finite.of_injective (fun c : Σ n, Cell X n =>
    (⟨(P.cells c.1 c.2).val,(P.cells c.1 c.2).property.1⟩ : ↥P.K.faces))
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have he : (P.cells n i).val = (P.cells m j).val := congrArg Subtype.val h
  have hnm := congrArg Finset.card he
  rw [(P.cells n i).property.2,(P.cells m j).property.2] at hnm
  obtain rfl := Nat.succ.inj hnm
  rw [(P.cells n).injective (Subtype.ext he)]

private def extend {V : Type} (s : Finset V) : (↥s → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := if h : i ∈ s then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' r x := by ext i; by_cases h : i ∈ s <;> simp [h]

/-- A direction parallel to a simplex can be followed a little way on both sides
of an interior point. -/
private theorem perturb {V : Type} {s : Finset V} {x : V → ℝ}
    (hx : x ∈ faceSet s) (pos : ∀ i ∈ s, 0 < x i)
    (w : V → ℝ) (hw : ∀ i, i ∉ s → w i = 0) (hz : ∑ i ∈ s, w i = 0) :
    ∃ r : ℝ, 0 < r ∧ r • w + x ∈ faceSet s ∧ (-r) • w + x ∈ faceSet s := by
  have ev : ∀ᶠ r : ℝ in 𝓝 0, r • w + x ∈ faceSet s := by
    have hp : ∀ᶠ r : ℝ in 𝓝 0, ∀ i : ↥s, 0 < r * w i + x i := by
      apply eventually_all.mpr
      intro i
      exact (show Continuous (fun r : ℝ => r * w i + x i) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using pos i i.property))
    filter_upwards [hp] with r hr
    refine ⟨fun i => ?_,fun i hi => by simp [hw i hi,hx.2.1 i hi],?_⟩
    · by_cases h : i ∈ s
      · exact (hr ⟨i,h⟩).le
      · simp [hw i h,hx.2.1 i h]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,hz,hx.2.2,mul_zero,zero_add]
  have neg : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  exact ((self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) |> fun h =>
    (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from h)
      ((ev.and (neg.eventually ev)).filter_mono nhdsWithin_le_nhds)).exists)

set_option maxHeartbeats 800000 in
private theorem dimensionBound {V W : Type} {s : Finset V} {t : Finset W} {x : V → ℝ}
    (hx : x ∈ faceSet s) (pos : ∀ i ∈ s, 0 < x i) (a : (V → ℝ) →ᵃ[ℝ] (W → ℝ))
    (ht : a x ∈ faceSet t) (nonneg : ∀ z ∈ faceSet s, ∀ j, 0 ≤ a z j)
    (total : ∀ z ∈ faceSet s, ∃ u : Finset W, a z ∈ faceSet u)
    (inj : InjOn a (faceSet s)) : s.card ≤ t.card := by
  let mass : (↥s → ℝ) →ₗ[ℝ] ℝ := ∑ i : ↥s, LinearMap.proj i
  let D := extend s - mass.smulRight x
  let L := (a.linear.comp D) + mass.smulRight (a x)
  let T : (↥s → ℝ) →ₗ[ℝ] (↥t → ℝ) := LinearMap.pi fun j => (LinearMap.proj j.val).comp L
  suffices Function.Injective T by
    simpa using LinearMap.finrank_le_finrank_of_injective this
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have ds (i) (hi : i ∉ s) : D v i = 0 := by simp [D,extend,hi,hx.2.1 i hi]
  have dz : ∑ i ∈ s, D v i = 0 := by
    have h : ∑ i ∈ s, extend s v i = mass v := by
      rw [← Finset.sum_coe_sort]
      simp [mass,extend,LinearMap.sum_apply]
    simp only [D,LinearMap.sub_apply,LinearMap.smulRight_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h,hx.2.2,mul_one,sub_self]
  obtain ⟨r,hr,hp,hm⟩ := perturb hx pos _ ds dz
  have eq (c : ℝ) (j : W) : a (c • D v + x) j = c * a.linear (D v) j + a x j := by
    have h : a (c • D v + x) = a.linear (c • D v) + a x := a.map_vadd _ _
    rw [h,map_smul]; rfl
  have van (j : W) (hj : j ∉ t) : a.linear (D v) j = 0 := by
    have p := nonneg _ hp j
    have m := nonneg _ hm j
    rw [eq,ht.2.1 j hj] at p m
    nlinarith
  have el (j : W) : a.linear (D v) j + mass v * a x j = 0 := by
    by_cases hj : j ∈ t
    · exact congrFun hv ⟨j,hj⟩
    · rw [van _ hj,ht.2.1 _ hj,mul_zero,add_zero]
  have scale : a (r • D v + x) = (1 - r * mass v) • a x := by
    ext j
    rw [eq,Pi.smul_apply,smul_eq_mul]
    linear_combination r * el j
  obtain ⟨u,hu⟩ := total _ hp
  have norm (z : W → ℝ) (i k : Finset W) (h : z ∈ faceSet i) (sub : i ⊆ k) :
      ∑ j ∈ k, z j = 1 :=
    (Finset.sum_subset sub (fun j _ hj => h.2.1 j hj)).symm.trans h.2.2
  have hs := norm _ u (u ∪ t) hu Finset.subset_union_left
  simp only [scale,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,norm _ t (u ∪ t) ht Finset.subset_union_right,mul_one] at hs
  have zero : mass v = 0 := by nlinarith
  rw [zero,mul_zero,sub_zero,one_smul] at scale
  have d : D v = 0 := (smul_eq_zero.mp (add_right_cancel
    ((inj hp hx scale).trans (zero_add x).symm))).resolve_left hr.ne'
  simp only [D,LinearMap.sub_apply,LinearMap.smulRight_apply,zero,zero_smul,sub_zero] at d
  ext i
  simpa [extend] using congrFun d i.val

theorem Refines.cellular {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y} (h : Refines P Q f) :
    IsCellular f := by
  intro n x hx
  obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hx
  have hy : f x ∈ ⋃ d, ⋃ j, openCell Y d j := by rw [CWStructure.cover]; trivial
  obtain ⟨d,j,hj⟩ := mem_iUnion₂.mp hy
  refine mem_iUnion₂.mpr ⟨d,?_,mem_iUnion.mpr ⟨j,hj⟩⟩
  rw [P.interiors] at hc
  rw [Q.interiors] at hj
  let s := (Q.cells d j).val
  have hs : s ∈ Q.K.faces := (Q.cells d j).property.1
  obtain ⟨u,_,a,ha⟩ := h s hs
  let embed : ↥(faceSet s) → ↥(realization Q.K) :=
    fun z => ⟨z.val,mem_iUnion₂.mpr ⟨s,hs,z.property⟩⟩
  have eq (z) (hz : z ∈ faceSet s) :
      a z = (P.h.symm (f.symm (Q.h (embed ⟨z,hz⟩)))).val := by
    have e := Q.h.symm_apply_apply (embed ⟨z,hz⟩)
    have r := (ha (Q.h (embed ⟨z,hz⟩)) (by rw [e]; exact hz)).2
    rw [e] at r
    exact r
  have ht : a (Q.h.symm (f x)).val ∈ faceSet (P.cells m c).val := by
    rw [(ha _ hj.1).2,f.symm_apply_apply]
    exact hc.1
  have le := dimensionBound hj.1 hj.2 a ht (fun z hz => by
      rw [eq z hz]
      have e := Q.h.symm_apply_apply (embed ⟨z,hz⟩)
      exact (ha _ (by rw [e]; exact hz)).1.1)
    (fun z hz => ⟨u,by
      rw [eq z hz]
      exact (ha (Q.h (embed ⟨z,hz⟩)) (by rw [Q.h.symm_apply_apply]; exact hz)).1⟩)
    (by
      intro z hz w hw he
      rw [eq z hz,eq w hw] at he
      exact congrArg Subtype.val (Q.h.injective (f.symm.injective
        (P.h.symm.injective (Subtype.ext he)))))
  rw [(Q.cells d j).property.2,(P.cells m c).property.2] at le
  omega


/-- Use a change of coefficients already constructed by the transport API. -/
theorem IntegralFiltration.ofChange {G H : Type} [Group G] [Group H] [Subsingleton H]
    {A : BasedComplex H} {K : BasedComplex G} {φ : H →* G}
    (a : Transport.Change φ A K) : IntegralFiltration K :=
  .integral A φ ⟨a.idx, a.w, a.bd⟩

open BasedComplex in
theorem IntegralFiltration.zero {G : Type} [Group G] {K : BasedComplex G}
    (h : IntegralFiltration K) (L : K.Split) (P : Presentation L) : value L P = 0 := by
  induction h with
  | @integral H _ _ K A φ a =>
    let change : Transport.Change φ A K := ⟨a.idx, a.w, a.bd⟩
    obtain ⟨M⟩ := hasSplit A
    obtain ⟨Q⟩ := hasPresentation M
    have := MatrixCriterion.trivialProof H
    rw [← Transport.Change.value_eq change M Q L P,Subsingleton.elim (value M Q) 0,map_zero]
  | @extension A K B e he _ _ ihA ihB =>
    obtain ⟨M⟩ := hasSplit A
    obtain ⟨N⟩ := hasSplit B
    obtain ⟨Q⟩ := hasPresentation M
    obtain ⟨R⟩ := hasPresentation N
    rw [AdditionProof e he M L N Q P R,ihA,ihB,zero_add]

theorem coneZero {G : Type} [Group G] {U V : Chains G} {a : SimpleMaps.Map U V}
    {K : BasedComplex G} (c : Cone a K) (h : IntegralFiltration K) :
    SimpleMaps.torsion a 0 := by
  obtain ⟨L⟩ := BasedComplex.hasSplit K
  obtain ⟨P⟩ := BasedComplex.hasPresentation L
  exact ⟨K,c,L,P,h.zero L P⟩

theorem relativeZero {A : Subcomplex X} {p : C(X,Z)} {b : Z} {K : BasedComplex (Pi1 Z b)}
    (c : Presents A p b K) (h : IntegralFiltration K) : relative A p b 0 := by
  obtain ⟨L⟩ := BasedComplex.hasSplit K
  obtain ⟨P⟩ := BasedComplex.hasPresentation L
  exact ⟨K,c,L,P,h.zero L P⟩

section Cells
open P202.Topology
variable {V : Type}

def abstractComplex (K : Structures.Complex V) : P202.Cellular.AbstractSimplicialComplex V where
  simplices := {s | s ∈ K.faces ∧ s.Nonempty}
  nonempty _ h := h.2
  face h sub hne := ⟨K.down h.1 sub,hne⟩

theorem weightsFace (z : Convexity.StdSimplex ℝ V) {s : Finset V} :
    (z.weights : V → ℝ) ∈ faceSet s ↔ z.weights.support ⊆ s := by
  constructor
  · intro h v hv
    exact by_contra fun hn => Finsupp.mem_support_iff.mp hv (h.2.1 v hn)
  · intro h
    exact ⟨fun v => z.nonneg v,fun v hv => Finsupp.notMem_support_iff.mp (mt (@h v) hv),
      (z.weights.sum_of_support_subset h (fun _ r => r) (fun _ _ => rfl)).symm.trans z.total⟩

theorem realHomeo (K : Structures.Complex V) (fin : K.faces.Finite) :
    ∃ e : (abstractComplex K).Realization ≃ₜ ↥(realization K),
      ∀ x, (e x).val = x.val.weights := by
  let J := abstractComplex K
  have : Finite J.Simplex := finite_coe_iff.mpr (fin.subset fun _ h => h.1)
  have : CompactSpace J.Realization := by
    constructor
    have eq : (⋃ s : J.Simplex, range (J.simplexChart s)) = univ := by
      apply eq_univ_of_forall
      intro p
      exact mem_iUnion.mpr ⟨⟨_,p.property⟩,(simplicialChart_range _ _ _).mpr (Finset.Subset.refl _)⟩
    rw [← eq]
    exact isCompact_iUnion fun s => isCompact_range (simplicialChartContinuous J s)
  let f : J.Realization → ↥(realization K) := fun p =>
    ⟨p.val.weights,mem_iUnion₂.mpr ⟨_,p.property.1,(weightsFace p.val).mpr (Finset.Subset.refl _)⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext (congrFun (congrArg Subtype.val h))))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp y.property
    let w := Finsupp.onFinset s y.val (fun i hi => by_contra fun hn => hi (hy.2.1 i hn))
    have sub : w.support ⊆ s := by
      intro i hi
      exact by_contra fun hn => Finsupp.mem_support_iff.mp hi (hy.2.1 i hn)
    let z : Convexity.StdSimplex ℝ V := ⟨w,fun i => hy.1 i,
      (w.sum_of_support_subset sub (fun _ r => r) (fun _ _ => rfl)).trans hy.2.2⟩
    exact ⟨⟨z,K.down hs sub,Convexity.StdSimplex.support_weights_nonempty z⟩,rfl⟩
  have cont : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous[⨆ s : J.Simplex,
      TopologicalSpace.coinduced (J.simplexChart s) inferInstance, _]
        (fun x : J.Realization => (x.val.weights : V → ℝ))
    rw [continuous_iSup_dom]
    intro s
    rw [continuous_coinduced_dom]
    apply continuous_pi
    intro i
    exact (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i).comp
      (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.1 → V))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩) cont,fun _ => rfl⟩

omit [CWStructure Y] in
theorem pushCW [T2Space Y] (f : X ≃ₜ Y) :
    ∃ (c : CWStructure Y) (idx : ∀ n, c.toCellStructure.Cell n ≃ Cell X n),
      let := c
      ∀ n j, openCell Y n j = f.symm ⁻¹' openCell X n (idx n j) := by
  let : CellStructure Y := ⟨Cell X,fun n j =>
    ⟨fun z => f (characteristic X n j z),f.continuous.comp (characteristic X n j).continuous⟩⟩
  have eq (n : ℕ) (j : Cell X n) : openCell Y n j = f.symm ⁻¹' openCell X n j := by
    ext y
    change (∃ z, f (interiorMap X n j z) = y) ↔ ∃ z, interiorMap X n j z = f.symm y
    exact exists_congr fun z => ⟨fun h => (congrArg f.symm h.symm |>.trans (f.symm_apply_apply _)).symm, fun h => (congrArg f h).trans (f.apply_symm_apply _)⟩
  refine ⟨cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,fun n => Equiv.refl _,eq⟩
  · intro n j
    exact f.isEmbedding.comp (CWStructure.interior_embedding n j)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro y hy hz
    dsimp only at hy hz
    erw [eq] at hy hz
    exact disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ a) (mem_univ b) hab) hy hz
  · simp only [eq,← preimage_iUnion]
    erw [CWStructure.cover (X := X),preimage_univ]
  · intro n j x hx
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n j hx)
    obtain ⟨k,z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨k,z,congrArg f hz⟩⟩
  · intro n j
    obtain ⟨s,hs⟩ := CWStructure.closure_finite n j
    refine ⟨s,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd,z,hz⟩ := mem_iUnion₂.mp (hs (mem_range_self x))
    exact mem_iUnion₂.mpr ⟨d,hd,z,congrArg f hz⟩
  · intro B
    exact f.isClosed_preimage.symm.trans (CWStructure.weak_topology (f ⁻¹' B))

def labels (K : Structures.Complex V) (n : ℕ) :
    {s : (abstractComplex K).Simplex // s.val.card = n+1} ≃
      {s : Finset V // s ∈ K.faces ∧ s.card = n+1} where
  toFun s := ⟨s.val.val,s.val.property.1,s.property⟩
  invFun s := ⟨⟨s.val,s.property.1,Finset.card_pos.mp (by rw [s.property.2]; omega)⟩,s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CWStructure X] in
theorem realizeTri [T2Space X] (K : Structures.Complex V) (fin : K.faces.Finite)
    (h : Triangulation K X) :
    ∃ (c : CWStructure X) (cells : ∀ n, c.toCellStructure.Cell n ≃
      {s : Finset V // s ∈ K.faces ∧ s.card = n+1}),
      let := c
      ∀ n j, openCell X n j = {x | (h.symm x).val ∈ faceSet (cells n j).val ∧
        ∀ i ∈ (cells n j).val, 0 < (h.symm x).val i} := by
  obtain ⟨a,ha⟩ := realHomeo K fin
  obtain ⟨w,i,hi⟩ := simplicialRealizationCW (abstractComplex K)
  obtain ⟨c,d,hd⟩ := pushCW (a.trans h)
  refine ⟨c,fun n => (d n).trans ((i n).trans (labels K n)),?_⟩
  intro _ n j
  rw [hd,(hi n (d n j)).1]
  ext x
  let p := a.symm (h.symm x)
  let s := (i n (d n j)).val
  have e : (h.symm x).val = p.val.weights := by rw [← ha p]; simp [p]
  change p ∈ (abstractComplex K).simplexChart s '' (abstractComplex K).simplexInterior s ↔
    (h.symm x).val ∈ faceSet s.val ∧ ∀ v ∈ s.val, 0 < (h.symm x).val v
  rw [simplicialChart_interior,e,weightsFace]
  constructor
  · intro he
    exact ⟨he.subset,fun v hv => lt_of_le_of_ne (p.val.nonneg v)
      (Ne.symm (Finsupp.mem_support_iff.mp (he.symm.subset hv)))⟩
  · rintro ⟨sub,pos⟩
    exact Finset.Subset.antisymm sub (fun v hv => Finsupp.mem_support_iff.mpr (pos v hv).ne')

theorem carrierOfCells (S : Set X) (cl : IsClosed S)
    (h : ∀ n j, (openCell X n j ∩ S).Nonempty → openCell X n j ⊆ S) :
    ∃ A : Subcomplex X, A.carrier = S := by
  let c (n : ℕ) := {j : Cell X n | openCell X n j ⊆ S}
  have cover : (⋃ n, ⋃ j : c n, openCell X n j.val) = S := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => iUnion_subset fun j => j.property
    intro x hx
    have ex : x ∈ ⋃ n, ⋃ j, openCell X n j := by rw [CWStructure.cover]; trivial
    obtain ⟨n,j,hj⟩ := mem_iUnion₂.mp ex
    exact mem_iUnion₂.mpr ⟨n,⟨j,h n j ⟨x,hj,hx⟩⟩,hj⟩
  exact ⟨⟨c,fun _ _ hj => (closure_minimal hj cl).trans cover.symm.subset⟩,cover⟩

theorem openCellConnected (n : ℕ) (j : Cell X n) : PreconnectedSpace ↥(openCell X n j) := by
  have : PreconnectedSpace ↥(OpenDisk n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_range (CWStructure.interior_embedding n j).continuous)

theorem subcomplexOfClopen {D S : Set X} (hd : IsClosed D) (hs : S ⊆ D)
    (cl : IsClopen (Subtype.val ⁻¹' S : Set ↥D))
    (cells : ∀ n j, (openCell X n j ∩ D).Nonempty → openCell X n j ⊆ D) :
    ∃ A : Subcomplex X, A.carrier = S := by
  have eq : Subtype.val '' (Subtype.val ⁻¹' S : Set ↥D) = S := by
    exact Subset.antisymm (image_preimage_subset _ _) fun x hx => ⟨⟨x,hs hx⟩,hx,rfl⟩
  apply carrierOfCells S (eq ▸ hd.isClosedMap_subtype_val _ cl.isClosed)
  rintro n j ⟨x,hx,hxs⟩
  have := openCellConnected n j
  let f : ↥(openCell X n j) → ↥D := fun y =>
    ⟨y.val,cells n j ⟨x,hx,hs hxs⟩ y.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have all := (cl.preimage cf).eq_univ ⟨⟨x,hx⟩,hxs⟩
  exact fun y hy => all.symm.subset (mem_univ ⟨y,hy⟩)

theorem Tri.subcomplex (P : Tri X) (D : Set X) (hd : IsClosed D)
    (L : Structures.Complex P.V)
    (hl : ∀ x : ↥(realization P.K), x.val ∈ realization L ↔ P.h x ∈ D)
    (S : Set X) (hs : S ⊆ D) (cl : IsClopen (Subtype.val ⁻¹' S : Set ↥D)) :
    ∃ A : Subcomplex X, A.carrier = S := by
  apply subcomplexOfClopen hd hs cl
  intro n j
  rw [P.interiors]
  rintro ⟨x,⟨_,pos⟩,hx⟩ y ⟨hy,_⟩
  have e (z : X) : (P.h.symm z).val ∈ realization L ↔ z ∈ D := by
    rw [hl,P.h.apply_symm_apply]
  obtain ⟨s,hsl,hx'⟩ := mem_iUnion₂.mp ((e x).mpr hx)
  have sub : (P.cells n j).val ⊆ s := by
    intro v hv
    exact by_contra fun hn => (pos v hv).ne' (hx'.2.1 v hn)
  exact (e y).mp (mem_iUnion₂.mpr ⟨_,L.down hsl sub,hy⟩)

end Cells

end IndexGeometry.TOP08.Subdivision
