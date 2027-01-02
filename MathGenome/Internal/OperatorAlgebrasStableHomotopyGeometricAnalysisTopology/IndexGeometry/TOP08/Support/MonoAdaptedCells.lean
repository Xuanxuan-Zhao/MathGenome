import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.RealProjectiveHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoAdaptedCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonoCollarRefinement

noncomputable section
open Set Topology P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.MonoCells

theorem cylinderSimplyConnected (k : ℕ) (hk : 2 ≤ k) : SimplyConnectedSpace (Cylinder k) := by
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let : SimplyConnectedSpace (↥(Sphere (k+1))) := (P202.Topology.spheresSimplyConnected k hk).2
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance, ?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  refine ⟨fun p q => ?_⟩
  open Path.Homotopic in
    exact (prod_projLeft_projRight p).symm.trans
      ((congrArg₂ Path.Homotopic.prod (Subsingleton.elim (projLeft p) (projLeft q))
        (Subsingleton.elim (projRight p) (projRight q))).trans (prod_projLeft_projRight q))

section Finite
variable {X : Type} [TopologicalSpace X] [T2Space X] [CellStructure X]
  [Finite (Σ n, Cell X n)]

/-- Finitely many compact characteristic disks give the weak topology directly. -/
theorem weakTopologyOfFinite
    (hc : ⋃ (n : ℕ) (c : Cell X n), openCell X n c = univ)
    (B : Set X) : IsClosed B ↔
      ∀ n (c : Cell X n), IsClosed (characteristic X n c ⁻¹' B) := by
  refine ⟨fun h n c => h.preimage (characteristic X n c).continuous, fun h => ?_⟩
  have eq : B = ⋃ i : Σ n, Cell X n,
      characteristic X i.1 i.2 '' (characteristic X i.1 i.2 ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := hc.symm ▸ mem_univ x
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
      obtain ⟨c,y,rfl⟩ := mem_iUnion.mp hn
      exact mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n y,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    ((h i.1 i.2).isCompact.image (characteristic X i.1 i.2).continuous).isClosed

/-- Assemble a finite regular disk decomposition with the original cell labels. -/
@[instance_reducible] def finiteRegularCW
    (he : ∀ n (c : Cell X n), IsEmbedding (characteristic X n c))
    (hd : (univ : Set (Σ n, Cell X n)).PairwiseDisjoint (fun c => openCell X c.1 c.2))
    (hc : ⋃ (n : ℕ) (c : Cell X n), openCell X n c = univ)
    (hb : ∀ n (c : Cell X n), MapsTo (boundaryMap X n c) univ (skeletonLT X n)) :
    CWStructure X := by
  classical
  letI := Fintype.ofFinite (Σ n, Cell X n)
  refine P202.Topology.cwStructureOfWeak ?_ hd hc hb ?_ (weakTopologyOfFinite hc)
  · intro n c
    apply (he n c).comp
    exact IsEmbedding.inclusion Metric.ball_subset_closedBall
  · intro n c
    refine ⟨Finset.univ, fun x _ => ?_⟩
    have hx : x ∈ ⋃ (m : ℕ) (d : Cell X m), openCell X m d := by rw [hc]; trivial
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    obtain ⟨d,hd'⟩ := mem_iUnion.mp hm
    exact mem_iUnion₂.mpr ⟨⟨m,d⟩, Finset.mem_univ _, hd'⟩
end Finite

section Boundary
variable {X : Type} [TopologicalSpace X] [CWStructure X]

/-- A closed union of open cells determines the prescribed boundary subcomplex. -/
theorem boundarySubcomplex (B : Set X) (hB : IsClosed B)
    (hs : ∀ n (c : Cell X n), (openCell X n c ∩ B).Nonempty → openCell X n c ⊆ B) :
    ∃ A : Subcomplex X, A.carrier = B := by
  let S := fun n => {c : Cell X n | openCell X n c ⊆ B}
  have e : (⋃ n, ⋃ d : S n, openCell X n d.val) = B := by
    refine Subset.antisymm (iUnion₂_subset fun n d => d.property) ?_
    intro x hx
    have h : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨n,⟨c,hs n c ⟨x,hc,hx⟩⟩,hc⟩
  exact ⟨⟨S,fun n c hc => by rw [e]; exact closure_minimal hc hB⟩,e⟩

theorem markedOfCenters {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {A : Subcomplex X} {embed : X → E} {P : Set X}
    (h : ∀ p : P, ∃ c : Relative A (k+1),
      characteristic X (k+1) c.val ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = p.val ∧
      SmoothCenter k A embed c) : Marked k A embed P := by
  choose f hf hs using h
  have inj : Function.Injective f := by
    intro p q e
    apply Subtype.ext
    rw [← hf p, ← hf q, e]
  refine ⟨⟨f,inj⟩,hf,hs,?_⟩
  intro n d p hp
  apply CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) p.val hp
  exact ⟨⟨0, Metric.mem_ball_self one_pos⟩, hf p⟩
end Boundary

section Coordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear left inverse of the derivative gives Euclidean coordinates
on the image of a parametrized disk near its center. -/
theorem projectedCoordinates {n : ℕ} (g : Eucl n → E)
    (hg : ContDiffAt ℝ ⊤ g 0) (hi : Function.Injective (fderiv ℝ g 0)) :
    ∃ (L : E →L[ℝ] Eucl n) (e : OpenPartialHomeomorph (Eucl n) (Eucl n)),
      (∀ v, e v = L (g v - g 0)) ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ (Eucl n)) 0 ∧
      ContDiffAt ℝ ⊤ e.symm 0 ∧
      ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ⊤ e v ∧ (fderiv ℝ e v).IsInvertible := by
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let f := fun v => L (g v - g 0)
  have hf : ContDiffAt ℝ ⊤ f 0 :=
    L.contDiff.contDiffAt.comp 0 (hg.sub contDiffAt_const)
  have h0 : f 0 = 0 := by simp [f]
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (Eucl n)).toContinuousLinearMap 0 := by
    have h := L.hasFDerivAt.comp 0
      ((hg.differentiableAt (by simp)).hasFDerivAt.sub_const (g 0))
    have eq : L.comp (fderiv ℝ g 0) = (ContinuousLinearEquiv.refl ℝ (Eucl n)).toContinuousLinearMap :=
      ContinuousLinearMap.ext hL
    rw [eq] at h
    exact h
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  refine ⟨L,e,fun v => rfl,hf.mem_toOpenPartialHomeomorph_source hd _,h0,hd,?_,?_⟩
  · have h := hf.to_localInverse hd (by simp)
    rw [h0] at h
    exact h
  · have inv : (fderiv ℝ f 0).IsInvertible := by
      rw [hd.fderiv]
      exact ⟨ContinuousLinearEquiv.refl ℝ (Eucl n),rfl⟩
    exact (hf.eventually (by simp)).and
      ((hf.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds)

variable {X : Type} [TopologicalSpace X] [CWStructure X] {k : ℕ} {A : Subcomplex X}
  {c : Relative A (k+1)} {embed : X → E} {p : X}

/-- The open top cell supplies an actual local homeomorphism at its center. -/
theorem Adapted.cellChart (H : Adapted k A)
    (hp : characteristic X (k+1) c.val ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p) :
    ∃ d : OpenPartialHomeomorph X (Eucl (k+1)), p ∈ d.source ∧ d p = 0 ∧
      ∀ᶠ v in 𝓝 (0 : Eucl (k+1)), ∀ hv : v ∈ Disk (k+1),
        d.symm v = characteristic X (k+1) c.val ⟨v,hv⟩ := by
  let z : ↥(OpenDisk (k+1)) := ⟨0,Metric.mem_ball_self one_pos⟩
  let : Nonempty (↥(OpenDisk (k+1))) := ⟨z⟩
  let f := interiorMap X (k+1) c.val
  have hf : IsOpenEmbedding f := ⟨CWStructure.interior_embedding _ _,H.topOpen c⟩
  have hi : IsOpenEmbedding (Subtype.val : ↥(OpenDisk (k+1)) → Eucl (k+1)) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let F := hf.toOpenPartialHomeomorph f
  let G := hi.toOpenPartialHomeomorph Subtype.val
  have h0 : f z = p := hp
  have hz : F.symm p = z := h0 ▸ hf.toOpenPartialHomeomorph_left_inv f
  refine ⟨F.symm.trans G,⟨?_,?_⟩,?_,?_⟩
  · exact ⟨z,mem_univ _,h0⟩
  · exact mem_univ _
  · rw [OpenPartialHomeomorph.trans_apply,hz]
    rfl
  · filter_upwards [Metric.ball_mem_nhds (0 : Eucl (k+1)) one_pos] with v hv h
    let u : ↥(OpenDisk (k+1)) := ⟨v,hv⟩
    have he : G.symm v = u := hi.toOpenPartialHomeomorph_left_inv _ (x := u)
    change f (G.symm v) = _
    rw [he]
    rfl

/-- In an ambient affine projection chart, the change of coordinates from
the characteristic disk is analytic in both directions and tangent to the
identity at the mark. This applies to both the cylinder and the round sphere. -/
theorem SmoothCenter.localCoordinates (h : SmoothCenter k A embed c) (H : Adapted k A)
    (hp : characteristic X (k+1) c.val ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p) :
    ∃ (L : E →L[ℝ] Eucl (k+1)) (d : OpenPartialHomeomorph X (Eucl (k+1)))
        (e : OpenPartialHomeomorph (Eucl (k+1)) (Eucl (k+1))),
      p ∈ d.source ∧ d p = 0 ∧ (∀ᶠ x in 𝓝 p, d x = L (embed x - embed p)) ∧
      ContDiffAt ℝ ⊤ (embed ∘ d.symm) 0 ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ (Eucl (k+1))) 0 ∧
      ContDiffAt ℝ ⊤ e.symm 0 ∧
      ∀ᶠ v in 𝓝 (0 : Eucl (k+1)), ContDiffAt ℝ ⊤ e v ∧ (fderiv ℝ e v).IsInvertible ∧
        ∀ hv : v ∈ Disk (k+1), d (characteristic X (k+1) c.val ⟨v,hv⟩) = e v := by
  obtain ⟨g,hg,hi,he⟩ := h
  obtain ⟨L,e,proj,hs,h0,hd,hsym,he'⟩ := projectedCoordinates g hg hi
  obtain ⟨a,ha,ha0,hinv⟩ := H.cellChart (c := c) hp
  have near : ∀ᶠ v in 𝓝 (0 : Eucl (k+1)), embed (a.symm v) = g v := by
    filter_upwards [hinv,he,Metric.closedBall_mem_nhds (0 : Eucl (k+1)) one_pos] with v h₁ h₂ hv
    rw [h₁ hv,h₂ hv]
  have hg0 : g 0 = embed p :=
    (he.self_of_nhds (Metric.mem_closedBall_self zero_le_one)).trans (congrArg embed hp)
  have at0 : 0 ∈ a.target := ha0 ▸ a.map_source ha
  have e0 : e.symm 0 = 0 := by simpa only [h0] using e.left_inv hs
  refine ⟨L,a.trans e,e,⟨ha,show a p ∈ e.source by rwa [ha0]⟩,?_,?_,?_,hs,h0,hd,hsym,?_⟩
  · rw [OpenPartialHomeomorph.trans_apply,ha0,h0]
  · have tend : Filter.Tendsto a (𝓝 p) (𝓝 0) := ha0 ▸ (a.continuousAt ha).tendsto
    filter_upwards [tend.eventually near,a.eventually_left_inverse ha] with x hx hx'
    rw [OpenPartialHomeomorph.trans_apply,proj,← hx,hx',hg0]
  · have tend : Filter.Tendsto e.symm (𝓝 0) (𝓝 0) := by
      simpa only [e0] using hsym.continuousAt.tendsto
    exact ((show ContDiffAt ℝ ⊤ g (e.symm 0) by rwa [e0]).comp 0 hsym).congr_of_eventuallyEq
      (tend.eventually near)
  · filter_upwards [he',hinv,a.symm.eventually_left_inverse at0] with v hv hi' ha'
    refine ⟨hv.1,hv.2,fun h' => ?_⟩
    rw [OpenPartialHomeomorph.trans_apply,← hi' h']
    exact congrArg e ha'

end Coordinates

/-- Pick arbitrarily many poles off a given point and shrink all radii
simultaneously. This also works for the empty family. -/
theorem smallHolesExist (k b : ℕ) (v : ↥(Sphere (k+2))) :
    ∃ H : Holes k b, (∀ i, H.radius i < dist v (H.pole i)) ∧ ∀ i, H.radius i < 1 := by
  classical
  let e := (P202.Topology.puncturedSphereHomeomorph (k+1) v).symm
  let a := Infinite.natEmbedding (Eucl (k+1))
  let p : Fin b → ↥(Sphere (k+2)) := fun i => (e (a i.val)).val
  have inj : Function.Injective p := fun _ _ h =>
    Fin.ext (a.injective (e.injective (Subtype.ext h)))
  let D : Finset ℝ := insert 1 ((Finset.univ.image fun i => dist v (p i)) ∪
    ((Finset.univ : Finset (Fin b)).offDiag.image fun ij => dist (p ij.1) (p ij.2)))
  have hD : ∀ x ∈ D, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact dist_pos.mpr (Ne.symm (show p i ≠ v from (e (a i.val)).property))
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp h
      exact dist_pos.mpr (inj.ne (Finset.mem_offDiag.mp hij).2.2)
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image D id ⟨1,Finset.mem_insert_self _ _⟩
  have hpos := hD r hr
  have hle : r ≤ 1 := hmin 1 (Finset.mem_insert_self _ _)
  refine ⟨⟨p,fun _ => r / 3, fun _ => ⟨by linarith, by linarith⟩,?_⟩,?_,?_⟩
  · intro i j hij
    have h : r ≤ dist (p i) (p j) := hmin _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hij⟩,rfl⟩)))
    linarith
  · intro i
    change r / 3 < dist v (p i)
    have h : r ≤ dist v (p i) := hmin _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    linarith
  · intro i
    change r / 3 < 1
    linarith

theorem holesExist (k b : ℕ) (v : ↥(Sphere (k+2))) :
    ∃ H : Holes k b, ∀ i, H.radius i < dist v (H.pole i) := by
  obtain ⟨H,h,_⟩ := smallHolesExist k b v
  exact ⟨H,h⟩

/-- Move the origin to any prescribed point of the open unit ball. The map
is a translation near zero and fixes the whole exterior, including the sphere. -/
theorem moveOrigin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : E) (ha : ‖a‖ < 1) :
    ∃ e : E ≃ₜ E, (∀ x, 1 ≤ ‖x‖ → e x = x) ∧
      ∀ᶠ x in 𝓝 (0 : E), e x = x + a := by
  obtain ⟨r,har,hr⟩ := exists_between ha
  have hr0 := (norm_nonneg a).trans_lt har
  let b := r⁻¹ • a
  have hb : ‖b‖ < 1 := by
    rw [show b = r⁻¹ • a from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
      inv_mul_lt_iff₀ hr0, mul_one]
    exact har
  let w := fun x : E => max (min (1 - ‖x‖) r) 0
  let f := fun x : E => x + w x • b
  have h : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) univ ‖b‖₊ := by
    intro x _ y _
    have hw : |w x - w y| ≤ ‖x-y‖ := by
      refine (abs_max_sub_max_le_abs _ _ _).trans
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
      · rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact abs_norm_sub_norm_le x y
      · simp
    change ‖(x + w x • b) - (y + w y • b) - (x - y)‖ ≤ ‖b‖ * ‖x-y‖
    rw [show x + w x • b - (y + w y • b) - (x - y) = (w x - w y) • b by
      rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg b)
  have hc : Subsingleton E ∨ ‖b‖₊ < ‖(ContinuousLinearMap.id ℝ E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with he | he
    · exact Or.inl he
    · right
      rw [ContinuousLinearMap.nnnorm_id, inv_one]
      exact_mod_cast hb
  refine ⟨h.toHomeomorph f hc, ?_, ?_⟩
  · intro x hx
    change f x = _
    have hx' : min (1 - ‖x‖) r ≤ 0 := (min_le_left _ _).trans (sub_nonpos.mpr hx)
    simp [f,w,max_eq_right hx']
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (sub_pos.mpr hr)] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    change f x = _
    have hx' : r ≤ 1 - ‖x‖ := by linarith
    simp [f,w,min_eq_right hx',max_eq_left hr0.le,b,smul_smul,hr0.ne']

structure DiskChange (n : ℕ) where
  disk : ↥(Disk n) ≃ₜ ↥(Disk n)
  ball : ↥(OpenDisk n) ≃ₜ ↥(OpenDisk n)
  interior : ∀ x, disk (interiorInclusion n x) = interiorInclusion n (ball x)
  fixed : ∀ x, disk (boundaryInclusion n x) = boundaryInclusion n x

theorem moveDisk {n : ℕ} (a : ↥(OpenDisk n)) :
    ∃ e : DiskChange n, ∀ᶠ x in 𝓝 (0 : Eucl n), ∀ h : x ∈ Disk n,
      (e.disk ⟨x,h⟩).val = x + a.val := by
  obtain ⟨e,he,h0⟩ := moveOrigin a.val (by simpa only [Metric.mem_ball,dist_zero_right] using a.property)
  have hlt (x : Eucl n) : ‖x‖ < 1 ↔ ‖e x‖ < 1 := by
    rw [← not_iff_not]
    simp only [not_lt]
    exact ⟨fun h => by rwa [he x h],fun h => by
      rwa [e.injective (he (e x) h)] at h⟩
  have hle (x : Eucl n) : ‖x‖ ≤ 1 ↔ ‖e x‖ ≤ 1 := by
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact iff_of_true h.le ((hlt x).mp h).le
    · rw [he x h]
  let d : ↥(Disk n) ≃ₜ ↥(Disk n) := e.subtype (fun x => by
    simpa [Disk,Metric.mem_closedBall] using hle x)
  let o : ↥(OpenDisk n) ≃ₜ ↥(OpenDisk n) := e.subtype (fun x => by
    simpa [OpenDisk,Metric.mem_ball] using hlt x)
  refine ⟨⟨d,o,fun _ => rfl,fun x => Subtype.ext (he x.val ?_)⟩,?_⟩
  · exact ge_of_eq (by simp)
  · filter_upwards [h0] with x hx using fun _ => hx

section Change
variable {X : Type} [TopologicalSpace X] [C : CWStructure X]
  (D : ∀ n, Cell X n → DiskChange n)

@[instance_reducible] def changeCharts : CellStructure X where
  Cell := Cell X
  characteristic n c := (characteristic X n c).comp ⟨(D n c).disk,(D n c).disk.continuous⟩

theorem changeOpen (n : ℕ) (c : Cell X n) :
    @openCell X _ (changeCharts D) n c = openCell X n c := by
  have h : @interiorMap X _ (changeCharts D) n c =
      interiorMap X n c ∘ (D n c).ball := by
    funext x
    change characteristic X n c ((D n c).disk (interiorInclusion n x)) = _
    rw [(D n c).interior]
    rfl
  unfold openCell
  rw [h, (D n c).ball.surjective.range_comp]

theorem changeClosed (n : ℕ) (c : Cell X n) :
    @closedCell X _ (changeCharts D) n c = closedCell X n c :=
  (D n c).disk.surjective.range_comp (characteristic X n c)

theorem changeBoundary (n : ℕ) (c : Cell X n) :
    @boundaryMap X _ (changeCharts D) n c = boundaryMap X n c := by
  funext x
  change characteristic X n c ((D n c).disk (boundaryInclusion n x)) = _
  rw [(D n c).fixed]
  rfl

variable {k : ℕ} {A : Subcomplex X} (H : Adapted k A)

@[instance_reducible] def changedCW (D : ∀ n, Cell X n → DiskChange n) (H : Adapted k A) : CWStructure X := by
  let inst : Finite (Σ n, Cell X n) := H.finite
  refine @finiteRegularCW X _ C.hausdorff (changeCharts D) inst ?_ ?_ ?_ ?_
  · intro n c
    exact (H.regular n c).comp (D n c).disk.isEmbedding
  · intro i _ j _ hij
    change Disjoint (@openCell X _ (changeCharts D) i.1 i.2)
      (@openCell X _ (changeCharts D) j.1 j.2)
    rw [changeOpen,changeOpen]
    exact C.disjoint_interiors (mem_univ _) (mem_univ _) hij
  · simp only [changeOpen]
    exact C.cover
  · intro n c
    unfold skeletonLT
    simp only [changeBoundary, changeOpen]
    exact C.boundary_lands n c

def changedA (H : Adapted k A) : @Subcomplex X _ (changedCW D H) := by
  refine @Subcomplex.mk X _ (changedCW D H) A.cells ?_
  intro n c hc
  change closure (@openCell X _ (changeCharts D) n c) ⊆
    ⋃ m, ⋃ d : A.cells m, @openCell X _ (changeCharts D) m d.val
  simp only [changeOpen]
  exact A.contains_closures n c hc

theorem changedCarrier (H : Adapted k A) :
    @Subcomplex.carrier X _ (changedCW D H) (changedA D H) = A.carrier := by
  change (⋃ m, ⋃ d : A.cells m, @openCell X _ (changeCharts D) m d.val) = _
  simp only [changeOpen]
  rfl

theorem changedIncident (H : Adapted k A) :
    @Incident X _ (changedCW D H) k (changedA D H) = Incident k A := by
  funext d c
  change (@boundaryMap X _ (changeCharts D) (k+1) c.val ⁻¹'
    @openCell X _ (changeCharts D) k d.val).Nonempty = _
  rw [changeBoundary,changeOpen]
  rfl

theorem changedAdapted (H : Adapted k A) :
    @Adapted X _ (changedCW D H) k (changedA D H) := by
  refine @Adapted.mk X _ (changedCW D H) k (changedA D H) H.connected H.simplyConnected H.finite H.dimension H.boundaryDim
    (fun n c => (H.regular n c).comp (D n c).disk.isEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro n d
    obtain ⟨c,hc⟩ := H.pure n d
    refine ⟨c,?_⟩
    change @closedCell X _ (changeCharts D) n d ⊆ @closedCell X _ (changeCharts D) (k+1) c.val
    rwa [changeClosed,changeClosed]
  · intro c
    change IsOpen (@openCell X _ (changeCharts D) (k+1) c.val)
    rw [changeOpen]
    exact H.topOpen c
  · intro d c h
    rw [changedIncident] at h
    change IsOpen (@boundaryMap X _ (changeCharts D) (k+1) c.val ⁻¹'
      @openCell X _ (changeCharts D) k d.val) ∧
      @openCell X _ (changeCharts D) k d.val ⊆ range (@boundaryMap X _ (changeCharts D) (k+1) c.val)
    rw [changeOpen,changeBoundary]
    exact H.patch d c h
  · rw [changedIncident]
    exact H.two
  · have e : @Adjacent X _ (changedCW D H) k (changedA D H) = Adjacent k A := by
      funext c d
      unfold Adjacent
      rw [changedIncident]
      rfl
    rw [e]
    exact H.dual

end Change

def DiskChange.identity (n : ℕ) : DiskChange n :=
  ⟨Homeomorph.refl _,Homeomorph.refl _,fun _ => rfl,fun _ => rfl⟩

def atDegree {X : Type} [TopologicalSpace X] [CellStructure X] {m : ℕ}
    (F : Cell X m → DiskChange m) (n : ℕ) : Cell X n → DiskChange n :=
  if h : m = n then h ▸ F else fun _ => DiskChange.identity n

/-- It suffices for the geometric construction to separate the points into
different top cell interiors with smooth regular parametrizations there.
Their locations inside those disks are completely arbitrary. -/
theorem recenter {X E : Type} [TopologicalSpace X] [C : CWStructure X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {A : Subcomplex X}
    (H : Adapted k A) (embed : X → E) (P : Set X)
    (c : P ↪ Cell X (k+1)) (a : P → ↥(OpenDisk (k+1)))
    (ha : ∀ p, interiorMap X (k+1) (c p) (a p) = p.val)
    (hs : ∀ p, ∃ g : Eucl (k+1) → E, ContDiffAt ℝ ⊤ g (a p).val ∧
      Function.Injective (fderiv ℝ g (a p).val) ∧
      ∀ᶠ v in 𝓝 (a p).val, ∀ h : v ∈ Disk (k+1),
        g v = embed (characteristic X (k+1) (c p) ⟨v,h⟩)) :
    ∃ (_ : CWStructure X) (B : Subcomplex X),
      B.carrier = @Subcomplex.carrier X _ C A ∧ Adapted k B ∧ Marked k B embed P := by
  classical
  choose d hd using fun p => moveDisk (a p)
  let F := Function.extend c d (fun _ => DiskChange.identity (k+1))
  let D := atDegree F
  have he (p : P) : D (k+1) (c p) = d p := by
    simp [D,atDegree,F,c.injective.extend_apply]
  refine ⟨changedCW D H,changedA D H,changedCarrier D H,changedAdapted D H,?_⟩
  apply @markedOfCenters X _ (changedCW D H) E _ _ k (changedA D H) embed P
  intro p
  refine ⟨⟨c p,H.boundaryDim _⟩,?_,?_⟩
  · change characteristic X (k+1) (c p)
      ((D (k+1) (c p)).disk ⟨0,Metric.mem_closedBall_self zero_le_one⟩) = _
    rw [he, ← ha p]
    apply congrArg (characteristic X (k+1) (c p))
    exact Subtype.ext (((hd p).self_of_nhds _).trans (zero_add _))
  · obtain ⟨g,hg,hi,heq⟩ := hs p
    refine ⟨fun x => g (x + (a p).val),?_,?_,?_⟩
    · have ht : ContDiffAt ℝ ⊤ (fun x : Eucl (k+1) => x + (a p).val) 0 :=
        contDiffAt_id.add contDiffAt_const
      exact ContDiffAt.comp 0 (by simpa using hg : ContDiffAt ℝ ⊤ g (0 + (a p).val)) ht
    · rwa [fderiv_comp_add_right,zero_add]
    · have ht : Filter.Tendsto (fun x => x + (a p).val) (𝓝 0) (𝓝 (a p).val) := by
        simpa using (continuousAt_id (x := (0 : Eucl (k+1)))).add_const (a p).val |>.tendsto
      filter_upwards [hd p, ht.eventually heq] with v hv hv' h
      change g (v + (a p).val) =
        embed (characteristic X (k+1) (c p) ((D (k+1) (c p)).disk ⟨v,h⟩))
      rw [he, ← hv h]
      rw [← hv h] at hv'
      exact hv' _

open P202.Topology.PartialSkeletonAttachment P202Specs.Topology

/-- Keep an arbitrary selection of the top disks, including possibly none.
The attaching spheres are retained in the lower skeleton. -/
theorem partialSimplyConnected {X : Type} [TopologicalSpace X] [CWStructure X]
    [Finite (Σ n, Cell X n)] [SimplyConnectedSpace X] (n : ℕ) (hn : 3 ≤ n)
    (S : Finset (Cell X n)) : SimplyConnectedSpace (carrier n S) := by
  let : PathConnectedSpace (skeletonLT X n) := skeleton_pathConnected n (by omega)
  let : PathConnectedSpace (carrier n S) := pathConnected n S (spherePoint n (by omega))
  obtain ⟨x⟩ := (inferInstance : Nonempty (skeletonLT X n))
  obtain ⟨M,hM,hm⟩ := exists_fullSkeleton (X := X) n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hM
  let y := boundedSkeletonInclusion n (n+j) (Nat.le_add_right n j) x
  let e := (Homeomorph.setCongr hm).trans (Homeomorph.Set.univ X)
  let E := P202.Topology.pointedHomeomorphEquiv e y (e y) rfl
  have ht : Subsingleton (Pi1 (skeletonLT X (n+j)) y) := E.injective.subsingleton
  have hu : Subsingleton (Pi1 (skeletonLT X n) x) :=
    (higher_boundedSkeletonInclusion_bijective n j hn x).1.subsingleton
  have hv : Subsingleton (Pi1 (carrier n S) (skeletonInclusion n S x)) :=
    (higher_skeletonInclusion_bijective n hn S x).2.subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,fun z γ => ?_⟩
  have hz : Subsingleton (Pi1 (carrier n S) z) :=
    (oppositeEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (skeletonInclusion n S x))).injective.subsingleton
  exact Quotient.eq.mp (congrArg pathClass (Subsingleton.elim (loopClass γ) (loopClass (Path.refl z))))


theorem deleteTopCells {X : Type} [TopologicalSpace X] [CWStructure X]
    [Finite (Σ n, Cell X n)] [SimplyConnectedSpace X] (n : ℕ) (hn : 3 ≤ n)
    (hd : ∀ m, Nonempty (Cell X m) → m ≤ n) (T : Set (Cell X n)) :
    SimplyConnectedSpace (↥((⋃ c ∈ T, openCell X n c)ᶜ : Set X)) := by
  classical
  let S := (allCells (X := X) n).filter (fun c => c ∉ T)
  have e : (⋃ c ∈ T, openCell X n c)ᶜ = carrier n S := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ ⋃ m, ⋃ d : Cell X m, openCell X m d := by rw [CWStructure.cover]; trivial
      obtain ⟨m,d,h⟩ := mem_iUnion₂.mp hu
      rcases (hd m ⟨d⟩).lt_or_eq with hlt | rfl
      · exact Or.inl (mem_iUnion.mpr ⟨m,mem_iUnion₂.mpr ⟨hlt,d,h⟩⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨d,Finset.mem_filter.mpr
          ⟨mem_allCells _ d,fun ht => hx (mem_iUnion₂.mpr ⟨d,ht,h⟩)⟩,h⟩)
    · intro hx h
      obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp h
      have unique (m) (d : Cell X m) (hxd : x ∈ openCell X m d) :
          (⟨m,d⟩ : Σ i, Cell X i) = ⟨n,c⟩ :=
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hxd hxc
      rcases hx with h | h
      · obtain ⟨m,hm,d,hxd⟩ := by simpa only [skeletonLT,mem_iUnion] using h
        exact hm.ne (congrArg Sigma.fst (unique m d hxd))
      · obtain ⟨d,hd',hxd⟩ := mem_iUnion₂.mp h
        have he : d = c := by simpa using unique n d hxd
        exact (Finset.mem_filter.mp hd').2 (he.symm ▸ hc)
  rw [e]
  exact partialSimplyConnected n hn S

/-- The round-hole case once the caps are top disks of a finite sphere decomposition. -/
theorem holesSimplyConnected {k b : ℕ} (hk : 2 ≤ k) (H : Holes k b)
    [CWStructure (↥(Sphere (k+2)))] [Finite (Σ n, Cell (↥(Sphere (k+2))) n)]
    (hd : ∀ n, Nonempty (Cell (↥(Sphere (k+2))) n) → n ≤ k+1)
    (c : Fin b → Cell (↥(Sphere (k+2))) (k+1))
    (hc : ∀ i, openCell _ (k+1) (c i) = Metric.ball (H.pole i) (H.radius i)) :
    SimplyConnectedSpace H.domain := by
  let : SimplyConnectedSpace (↥(Sphere (k+2))) :=
    (P202.Topology.spheresSimplyConnected (k+1) (by omega)).2
  have e : H.domain = (⋃ d ∈ range c, openCell _ (k+1) d)ᶜ := by
    ext x
    simp [Holes.domain,hc,Metric.mem_ball]
  rw [e]
  exact deleteTopCells _ (by omega) hd (range c)


section ConvexDisk
variable {n : ℕ} (s : Set (Eucl n))

/-- The cut-off makes the radial change exactly linear around zero, even
when the boundary of the convex body has corners. -/
def scale (x : Eucl n) : ℝ := max 1 ((1 - ‖x‖ + 2 * gauge s x) / 2)
def backScale (x : Eucl n) : ℝ := min 1 (2 + ‖x‖ - 2 * gauge s x)
def radial (x : Eucl n) := (scale s x)⁻¹ • x

theorem scale_pos (x : Eucl n) : 0 < scale s x := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem scale_continuous (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) : Continuous (scale s) := by
  unfold scale
  have h := continuous_gauge hc h0
  fun_prop

theorem radial_identity (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, radial s x = x := by
  have h : ∀ᶠ x in 𝓝 0, gauge s x < 1/2 :=
    (continuous_gauge hc h0).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h] with x hx
  have hle : (1 - ‖x‖ + 2 * gauge s x) / 2 ≤ 1 := by linarith [norm_nonneg x]
  simp [radial,scale,max_eq_left hle]

theorem backScale_radial (x : Eucl n) : backScale s (radial s x) = (scale s x)⁻¹ := by
  have h := scale_pos s x
  unfold backScale radial
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le),
    gauge_smul_of_nonneg (inv_nonneg.mpr h.le),smul_eq_mul]
  apply mul_left_cancel₀ h.ne'
  rw [mul_inv_cancel₀ h.ne', mul_min_of_nonneg _ _ h.le, mul_one]
  have e : scale s x * (2 + (scale s x)⁻¹ * ‖x‖ - 2 * ((scale s x)⁻¹ * gauge s x)) =
      2 * scale s x + ‖x‖ - 2 * gauge s x := by field_simp
  rw [e]
  unfold scale
  grind

theorem radial_injective : Function.Injective (radial s) := by
  have h : Function.LeftInverse (fun y => (backScale s y)⁻¹ • y) (radial s) := by
    intro x
    dsimp only
    rw [backScale_radial,inv_inv]
    exact smul_inv_smul₀ (scale_pos s x).ne' x
  exact h.injective

theorem scale_back (y : Eucl n) (hy : 0 < backScale s y) :
    scale s ((backScale s y)⁻¹ • y) = (backScale s y)⁻¹ := by
  unfold scale
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le),
    gauge_smul_of_nonneg (inv_nonneg.mpr hy.le),smul_eq_mul]
  apply mul_left_cancel₀ hy.ne'
  rw [mul_inv_cancel₀ hy.ne', mul_max_of_nonneg _ _ hy.le, mul_one]
  have e : backScale s y * ((1 - (backScale s y)⁻¹ * ‖y‖ +
      2 * ((backScale s y)⁻¹ * gauge s y)) / 2) =
      (backScale s y - ‖y‖ + 2 * gauge s y) / 2 := by field_simp
  rw [e]
  unfold backScale
  grind

theorem radial_image (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) (hs : IsClosed s)
    (hb : s ⊆ Disk n) : radial s '' Disk n = s := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    apply (show closure s ⊆ s from hs.closure_eq.subset)
    apply (gauge_le_one_iff_mem_closure hc h0).mp
    unfold radial
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (scale_pos s x).le),smul_eq_mul,
      inv_mul_le_iff₀ (scale_pos s x),mul_one]
    exact le_trans (by linarith : gauge s x ≤ (1 - ‖x‖ + 2 * gauge s x) / 2) (le_max_right _ _)
  · intro y hy
    have hy' : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hb hy
    have hgy := gauge_le_one_of_mem hy
    have hle : ‖y‖ ≤ backScale s y := le_min hy' (by linarith)
    have hpos : 0 < backScale s y := by
      rcases eq_or_ne y 0 with rfl | h
      · simp [backScale]
      · exact lt_of_lt_of_le (norm_pos_iff.mpr h) hle
    refine ⟨(backScale s y)⁻¹ • y,?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_le_iff₀ hpos,mul_one]
      exact hle
    · unfold radial
      rw [scale_back s y hpos,inv_inv,smul_inv_smul₀ hpos.ne']

theorem radial_ball (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) (hs : IsClosed s)
    (hb : s ⊆ Disk n) : radial s '' OpenDisk n = interior s := by
  have iff' (x : Eucl n) : radial s x ∈ interior s ↔ x ∈ OpenDisk n := by
    rw [← gauge_lt_one_iff_mem_interior hc h0,Metric.mem_ball,dist_zero_right]
    unfold radial
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (scale_pos s x).le),smul_eq_mul,
      inv_mul_lt_iff₀ (scale_pos s x),mul_one,scale,lt_max_iff]
    constructor
    · rintro (h|h)
      · have hi := interior_mono hb ((gauge_lt_one_iff_mem_interior hc h0).mp h)
        rwa [Disk,interior_closedBall _ one_ne_zero,Metric.mem_ball,dist_zero_right] at hi
      · linarith
    · exact fun h => Or.inr (by linarith)
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => (iff' x).mpr hx) ?_
  intro y hy
  obtain ⟨x,_,rfl⟩ := show y ∈ radial s '' Disk n by
    rw [radial_image s hc h0 hs hb]
    exact interior_subset hy
  exact ⟨x,(iff' x).mp hy,rfl⟩

theorem convexParametrization (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) (hs : IsClosed s)
    (hb : s ⊆ Disk n) :
    ∃ f : C(↥(Disk n),Eucl n), IsEmbedding f ∧ range f = s ∧
      range (f ∘ interiorInclusion n) = interior s ∧
      ∀ᶠ x in 𝓝 0, ∀ h : x ∈ Disk n, f ⟨x,h⟩ = x := by
  have hcont : Continuous (radial s) :=
    ((scale_continuous s hc h0).inv₀ fun x => (scale_pos s x).ne').smul continuous_id
  let f : C(↥(Disk n), Eucl n) := ⟨_,hcont.comp continuous_subtype_val⟩
  refine ⟨f, (f.continuous.isClosedEmbedding
    ((radial_injective s).comp Subtype.val_injective)).isEmbedding,?_,?_,?_⟩
  · exact (range_comp (radial s) (Subtype.val : Disk n → Eucl n)).trans
      (by rw [Subtype.range_val,radial_image s hc h0 hs hb])
  · exact (range_comp (radial s) (Subtype.val : OpenDisk n → Eucl n)).trans
      (by rw [Subtype.range_val,radial_ball s hc h0 hs hb])
  · filter_upwards [radial_identity s hc h0] with x hx using fun _ => hx

end ConvexDisk


open scoped RealInnerProductSpace
open Submodule
namespace Position
variable {k : ℕ}

abbrev Space (k : ℕ) := ℝ × Eucl (k+1)
def coord (p : Cylinder k) : Space k := (p.1.val,p.2.val)
def height (x : Eucl (k+1)) : ℝ := x (Fin.last k)

theorem rotate (P : Set (Cylinder k)) (hP : P.Finite) :
    ∃ R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1),
      (∀ p : P, height (R p.val.2.val) ≠ 0) ∧
      ∀ p q : P, height (R p.val.2.val) = height (R q.val.2.val) → p.val.2 = q.val.2 := by
  classical
  let u : Eucl (k+1) := EuclideanSpace.single (Fin.last k) 1
  have hu : ‖u‖ = 1 := by simp [u]
  let S := insert u (insert 0 (Prod.snd '' (coord '' P)))
  have hS : S.Finite := ((hP.image coord).image Prod.snd).insert 0 |>.insert u
  let W := (S ×ˢ S) \ {p | p.1 = p.2}
  let : Finite W := (hS.prod hS).sdiff
  obtain ⟨l,hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : W => p.val.1 - p.val.2) (fun p => sub_ne_zero.mpr p.property.2)
  have sep (x y : Eucl (k+1)) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      l (x - y) ≠ 0 := hl ⟨(x,y),⟨hx,hy⟩,hne⟩
  let v := (InnerProductSpace.toDual ℝ _).symm l.toContinuousLinearMap
  have hv (x) : ⟪v,x⟫ = l x := by
    change (InnerProductSpace.toDual ℝ _ v) x = _
    simp [v]
  have hv0 : v ≠ 0 := by
    intro he
    apply sep u 0 (by simp [S]) (by simp [S]) (by intro h; simp [h] at hu)
    rw [← hv,he,inner_zero_left]
  let w := NormedSpace.normalize v
  have hw : ‖w‖ = ‖u‖ := (NormedSpace.norm_normalize_eq_one_iff.mpr hv0).trans hu.symm
  let R := (ℝ ∙ (w - u))ᗮ.reflection
  have hR : R w = u := reflection_sub hw
  have hh (x) : height (R x) = ‖v‖⁻¹ * l x := by
    have he := R.inner_map_map w x
    rw [hR,show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_left,hv] at he
    simpa [u,EuclideanSpace.inner_single_left,height] using he
  have inj : Set.InjOn (fun x => height (R x)) S := by
    intro x hx y hy he
    by_contra hn
    apply sep x y hx hy hn
    rw [map_sub,sub_eq_zero]
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hv0)) ((hh x).symm.trans (he.trans (hh y)))
  have mem (p : P) : p.val.2.val ∈ S :=
    mem_insert_of_mem _ (mem_insert_of_mem _ ⟨coord p.val,⟨p.val,p.property,rfl⟩,rfl⟩)
  refine ⟨R,?_,fun p q h => Subtype.ext (inj (mem p) (mem q) h)⟩
  intro p h
  have he : p.val.2.val = 0 := inj (mem p) (by simp [S]) (by simpa [height] using h)
  have hm := p.val.2.property
  simp [he,Sphere] at hm

def shear (t a : ℝ) := (t * Real.exp a) / (1-t+t*Real.exp a)

theorem denom {t : ℝ} (ht : t ∈ I) (a : ℝ) : 0 < 1-t+t*Real.exp a := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg ht.1 (Real.exp_pos a).le)
  · rw [h]; simpa using Real.exp_pos a

theorem shear_mem {t : ℝ} (ht : t ∈ I) (a : ℝ) : shear t a ∈ I := by
  refine ⟨div_nonneg (mul_nonneg ht.1 (Real.exp_pos a).le) (denom ht a).le, ?_⟩
  rw [shear,div_le_iff₀ (denom ht a)]
  linarith [ht.2]

theorem shear_inv {t : ℝ} (ht : t ∈ I) (a : ℝ) : shear (shear t a) (-a) = t := by
  have h := denom ht a
  have g := denom (shear_mem ht a) (-a)
  rw [shear,div_eq_iff g.ne']
  unfold shear
  rw [Real.exp_neg]
  field_simp
  ring

theorem odds {t : ℝ} (ht : t ∈ I) (ht1 : t ≠ 1) (a : ℝ) :
    shear t a / (1 - shear t a) = t / (1-t) * Real.exp a := by
  have h := denom ht a
  have h' : 0 < 1 - shear t a := by
    rw [sub_pos,shear,div_lt_iff₀ h]
    linarith [lt_of_le_of_ne ht.2 ht1]
  rw [div_eq_iff h'.ne']
  unfold shear
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  field_simp
  ring

def drift (k : ℕ) (c : ℝ) (z : Space k) : Space k :=
  (shear z.1 (c * height z.2),z.2)

theorem drift_smooth (c : ℝ) {z : Space k} (hz : z.1 ∈ I) :
    ContDiffAt ℝ ⊤ (drift k c) z := by
  have hd := (denom hz (c * height z.2)).ne'
  unfold drift shear height
  unfold height at hd
  fun_prop (disch := exact hd)

theorem drift_left (c : ℝ) {z : Space k} (hz : z.1 ∈ I) :
    drift k (-c) (drift k c z) = z := by
  ext1
  · simp only [drift,neg_mul,shear_inv hz]
  · rfl

def timeMap (c : ℝ) (p : Cylinder k) : Cylinder k :=
  (⟨_,shear_mem p.1.property (c * height p.2.val)⟩,p.2)

theorem timeMap_cont (c : ℝ) : Continuous (timeMap (k := k) c) := by
  refine Continuous.prodMk ?_ continuous_snd
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun p =>
    (((drift_smooth c (z := coord p) p.1.property).continuousAt.comp
      (show ContinuousAt coord p by unfold coord; fun_prop)).fst)

def times (k : ℕ) (c : ℝ) : Cylinder k ≃ₜ Cylinder k where
  toFun := timeMap c
  invFun := timeMap (-c)
  left_inv p := Prod.ext (Subtype.ext (congrArg Prod.fst (drift_left c (z := coord p) p.1.property))) rfl
  right_inv p := by
    have h := drift_left (-c) (z := coord p) p.1.property
    rw [neg_neg] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) rfl
  continuous_toFun := timeMap_cont c
  continuous_invFun := timeMap_cont (-c)

def orient (R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1)) (p : Cylinder k) : Cylinder k :=
  (p.1,⟨R p.2.val, by simpa only [Metric.mem_sphere,dist_zero_right,R.norm_map] using p.2.property⟩)

def orientHomeo (R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1)) : Cylinder k ≃ₜ Cylinder k where
  toFun := orient R
  invFun := orient R.symm
  left_inv p := Prod.ext rfl (Subtype.ext (R.symm_apply_apply _))
  right_inv p := Prod.ext rfl (Subtype.ext (R.apply_symm_apply _))
  continuous_toFun := by unfold orient; fun_prop
  continuous_invFun := by unfold orient; fun_prop

def ends (p : Cylinder k) := p.1 = 0 ∨ p.1 = 1

theorem logOdds {t : ℝ} (h : 0 < t) (h' : t < 1) (a : ℝ) :
    Real.log (shear t a / (1 - shear t a)) = Real.log (t / (1-t)) + a := by
  rw [odds ⟨h.le,h'.le⟩ h'.ne,Real.log_mul (div_pos h (sub_pos.mpr h')).ne'
    (Real.exp_pos _).ne', Real.log_exp]

theorem separate (P : Set (Cylinder k)) (hP : P.Finite) (he : Disjoint P {p | ends p}) :
    ∃ (R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1)) (c : ℝ),
      let F := (orientHomeo R).trans (times k c)
      (∀ p : P, height (F p.val).2.val ≠ 0) ∧
      Function.Injective (fun p : P => (F p.val).1) := by
  obtain ⟨R,hR,hsep⟩ := rotate P hP
  let t := fun p : P => p.val.1.val
  let a := fun p : P => height (R p.val.2.val)
  let l := fun p : P => Real.log (t p / (1 - t p))
  let : Finite P := hP
  obtain ⟨c,hc⟩ := (finite_range (fun pq : P × P =>
    (l pq.2 - l pq.1) / (a pq.1 - a pq.2))).exists_notMem
  refine ⟨R,c,hR,?_⟩
  intro p q h
  have eq : shear (t p) (c * a p) = shear (t q) (c * a q) := congrArg Subtype.val h
  have hl (p : P) : Real.log (shear (t p) (c * a p) / (1 - shear (t p) (c * a p))) =
      l p + c * a p := by
    have hn := disjoint_left.mp he p.property
    exact logOdds (lt_of_le_of_ne p.val.1.property.1 (fun e => hn (Or.inl (Subtype.ext e.symm))))
      (lt_of_le_of_ne p.val.1.property.2 (fun e => hn (Or.inr (Subtype.ext e)))) _
  have hlin := hl p
  rw [eq,hl q] at hlin
  have ha : a p = a q := by
    by_contra hne
    apply hc
    refine ⟨(p,q),?_⟩
    change (l q - l p) / (a p - a q) = c
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    linarith
  rw [ha] at eq
  have ht := congrArg (fun r => shear r (-(c * a q))) eq
  rw [shear_inv p.val.1.property,shear_inv q.val.1.property] at ht
  exact Subtype.ext (Prod.ext (Subtype.ext ht) (hsep p q ha))

theorem times_ends (c : ℝ) (p : Cylinder k) : ends (times k c p) ↔ ends p := by
  have fixed (c : ℝ) (p : Cylinder k) (hp : ends p) : times k c p = p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change shear p.1.val (c * height p.2.val) = p.1.val
    rcases hp with h|h
    · simp [shear,h]
    · simp [shear,h,Real.exp_ne_zero]
  constructor
  · intro h
    have eq := fixed (-c) (times k c p) h
    change (times k c).symm (times k c p) = _ at eq
    rw [Homeomorph.symm_apply_apply] at eq
    rwa [eq]
  · intro h
    rwa [fixed c p h]

theorem drift_inj (c : ℝ) {z : Space k} (hz : z.1 ∈ Set.Ioo 0 1) :
    Function.Injective (fderiv ℝ (drift k c) z) := by
  have ht := Ioo_subset_Icc_self hz
  have h : drift k (-c) ∘ drift k c =ᶠ[𝓝 z] id := by
    filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hz)] with x hx
    exact drift_left c (Ioo_subset_Icc_self hx)
  have e := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp z
    ((drift_smooth (-c) (z := drift k c z) (shear_mem ht _)).differentiableAt (by simp))
    ((drift_smooth c ht).differentiableAt (by simp))] at e
  intro x y he
  have h' := congrArg (fderiv ℝ (drift k (-c)) (drift k c z)) he
  change (_ : Space k) = _ at h'
  exact (DFunLike.congr_fun e x).symm.trans (h'.trans (DFunLike.congr_fun e y))

def undo (R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1)) (c : ℝ) : Space k → Space k :=
  (fun z : Space k => (z.1,R.symm z.2)) ∘ drift k (-c)

theorem undo_smooth (R : Eucl (k+1) ≃ₗᵢ[ℝ] Eucl (k+1)) (c : ℝ)
    {z : Space k} (hz : z.1 ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ ⊤ (undo R c) z ∧ Function.Injective (fderiv ℝ (undo R c) z) := by
  let L : Space k →L[ℝ] Space k := (ContinuousLinearMap.fst ℝ ℝ _).prod
    (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hl : Function.Injective L := fun _ _ h =>
    by have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h; exact Prod.ext h₁ (R.symm.injective h₂)
  have hd := drift_smooth (-c) (z := z) (Ioo_subset_Icc_self hz)
  change ContDiffAt ℝ ⊤ (L ∘ drift k (-c)) z ∧ Function.Injective (fderiv ℝ (L ∘ drift k (-c)) z)
  refine ⟨L.contDiff.contDiffAt.comp z hd, ?_⟩
  rw [fderiv_comp z L.differentiableAt (hd.differentiableAt (by simp)), L.fderiv]
  exact hl.comp (drift_inj (-c) hz)

theorem genericPosition (P : Set (Cylinder k)) (hp : P.Finite) (he : Disjoint P {p | ends p}) :
    ∃ (F : Cylinder k ≃ₜ Cylinder k) (G : Space k → Space k),
      (∀ p, ends (F p) ↔ ends p) ∧
      (∀ p, ends p → (F p).1 = p.1) ∧
      (∀ p, coord (F.symm p) = G (coord p)) ∧
      (∀ z, z.1 ∈ Set.Ioo 0 1 → ContDiffAt ℝ ⊤ G z ∧ Function.Injective (fderiv ℝ G z)) ∧
      (∀ p : P, height (F p.val).2.val ≠ 0) ∧
      Function.Injective (fun p : P => (F p.val).1) := by
  obtain ⟨R,c,hR,hc⟩ := separate P hp he
  have hfix (p : Cylinder k) (h : ends p) : (times k c (orient R p)).1 = p.1 := by
    apply Subtype.ext
    change shear p.1.val (c * height (R p.2.val)) = p.1.val
    rcases h with h|h
    · simp [shear,h]
    · simp [shear,h,Real.exp_ne_zero]
  exact ⟨(orientHomeo R).trans (times k c),undo R c,fun p => times_ends c (orient R p),hfix,
    fun _ => rfl,fun _ => undo_smooth R c,hR,hc⟩
end Position

structure Grid where
  cuts : Finset ℝ
  zero : 0 ∈ cuts
  one : 1 ∈ cuts
  bounds : ∀ x ∈ cuts, x ∈ I

namespace Grid
variable (G : Grid)
structure Edge where
  lo : ℝ
  hi : ℝ
  left : lo ∈ G.cuts
  right : hi ∈ G.cuts
  lt : lo < hi
  gap : ∀ x ∈ G.cuts, lo < x → x < hi → False

variable {G}
@[ext] theorem Edge.ext {a b : Edge G} (hl : a.lo = b.lo) (hr : a.hi = b.hi) : a = b := by
  cases a; cases b; congr

instance : Finite G.Edge := by
  apply Finite.of_injective (fun e : Edge G =>
    ((⟨e.lo,e.left⟩ : G.cuts), (⟨e.hi,e.right⟩ : G.cuts)))
  intro a b he
  have h := congrArg Prod.fst he
  have h' := congrArg Prod.snd he
  exact Edge.ext (congrArg Subtype.val h) (congrArg Subtype.val h')

theorem exists_edge {x : ℝ} (hx : x ∈ I) (hn : x ∉ G.cuts) :
    ∃ e : G.Edge, x ∈ Ioo e.lo e.hi := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (G.cuts.filter (· ≤ x)) id
    ⟨0, Finset.mem_filter.mpr ⟨G.zero,hx.1⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (G.cuts.filter (x ≤ ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨G.one,hx.2⟩⟩
  obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
  have h₁ := lt_of_le_of_ne hax (fun h => hn (h ▸ ha))
  have h₂ := lt_of_le_of_ne hxb (fun h => hn (h ▸ hb))
  refine ⟨⟨a,b,ha,hb,h₁.trans h₂,?_⟩,h₁,h₂⟩
  intro y hy hay hyb
  rcases le_total y x with h | h
  · exact hay.not_ge (hmax y (Finset.mem_filter.mpr ⟨hy,h⟩))
  · exact hyb.not_ge (hmin y (Finset.mem_filter.mpr ⟨hy,h⟩))

theorem rightEdge {x : ℝ} (hx : x ∈ G.cuts) (h : x < 1) :
    ∃ e : G.Edge, e.lo = x := by
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (G.cuts.filter (x < ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨G.one,h⟩⟩
  obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
  exact ⟨⟨x,b,hx,hb,hxb,fun y hy hxy hyb =>
    hyb.not_ge (hmin y (Finset.mem_filter.mpr ⟨hy,hxy⟩))⟩,rfl⟩

theorem leftEdge {x : ℝ} (hx : x ∈ G.cuts) (h : 0 < x) :
    ∃ e : G.Edge, e.hi = x := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (G.cuts.filter (· < x)) id
    ⟨0, Finset.mem_filter.mpr ⟨G.zero,h⟩⟩
  obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
  exact ⟨⟨a,x,ha,hx,hax,fun y hy hay hyx =>
    hay.not_ge (hmax y (Finset.mem_filter.mpr ⟨hy,hyx⟩))⟩,rfl⟩

theorem Edge.eq_of_cross {a b : G.Edge} (h : a.lo < b.hi) (g : b.lo < a.hi) : a = b := by
  have he : a.lo = b.lo := le_antisymm
    (le_of_not_gt fun h' => b.gap _ a.left h' h)
    (le_of_not_gt fun h' => a.gap _ b.left h' g)
  exact Edge.ext he (le_antisymm
    (le_of_not_gt fun h' => a.gap _ b.right h h')
    (le_of_not_gt fun h' => b.gap _ a.right g h'))

theorem two_edges {x : ℝ} (hx : x ∈ G.cuts) (h : x ∈ Ioo (0:ℝ) 1) :
    ∃ a b : G.Edge, a ≠ b ∧ ∀ e : G.Edge, x ∈ Icc e.lo e.hi ↔ e = a ∨ e = b := by
  obtain ⟨a,ha⟩ := leftEdge hx h.1
  obtain ⟨b,hb⟩ := rightEdge hx h.2
  refine ⟨a,b,fun he => a.lt.ne (by rw [ha,he,hb]),fun e => ?_⟩
  constructor
  · rintro ⟨hl,hr⟩
    rcases hl.lt_or_eq with hl | hl
    · have hr' := hr.eq_or_lt.resolve_right (e.gap _ hx hl)
      exact Or.inl (Edge.eq_of_cross (ha.symm ▸ hl) (by rw [← hr',← ha]; exact a.lt))
    · exact Or.inr (Edge.eq_of_cross (by rw [hl,← hb]; exact b.lt) (by rw [hb,← hl]; exact e.lt))
  · rintro (rfl|rfl)
    · rw [← ha]; exact ⟨e.lt.le,le_rfl⟩
    · rw [← hb]; exact ⟨le_rfl,e.lt.le⟩

def Touch (a b : G.Edge) := a.hi = b.lo ∨ b.hi = a.lo

theorem linked (a b : G.Edge) : Relation.ReflTransGen Touch a b := by
  classical
  let := Fintype.ofFinite G.Edge
  suffices h : ∀ p q : G.Edge, p.lo ≤ q.lo → Relation.ReflTransGen Touch p q by
    rcases le_total a.lo b.lo with ha | hb
    · exact h a b ha
    · have : Std.Symm (@Touch G) := ⟨fun _ _ h => Or.symm h⟩
      exact Relation.ReflTransGen.stdSymm.symm _ _ (h b a hb)
  intro p q hpq
  let S := Finset.univ.filter (fun e : G.Edge => e.lo ≤ q.lo ∧ Relation.ReflTransGen Touch p e)
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S Edge.lo
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpq,.refl⟩⟩
  obtain ⟨_,hle,hr⟩ := Finset.mem_filter.mp hm
  rcases hle.lt_or_eq with h | h
  · have hmq : m.hi ≤ q.lo := le_of_not_gt (m.gap _ q.left h)
    obtain ⟨r,he⟩ := rightEdge m.right (hmq.trans_lt (q.lt.trans_le (G.bounds _ q.right).2))
    have hmem : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he.symm ▸ hmq,hr.tail (Or.inl he.symm)⟩
    exact False.elim (m.lt.not_ge (he ▸ hmax r hmem : m.hi ≤ m.lo))
  · have e : m = q := Edge.eq_of_cross (h.symm ▸ q.lt) (h ▸ m.lt)
    exact e ▸ hr

def Separates (G : Grid) (A : Set ℝ) : Prop :=
  Disjoint A (G.cuts : Set ℝ) ∧
  ∀ x ∈ A, ∀ y ∈ A, x < y → ∃ z ∈ G.cuts, x < z ∧ z < y

theorem exists_separating (A : Set ℝ) (ha : A.Finite) (hi : A ⊆ Ioo 0 1) :
    ∃ G : Grid, G.Separates A := by
  classical
  let T := (A ×ˢ A) ∩ {p | p.1 < p.2}
  let : Finite T := (ha.prod ha).inter_of_left _
  choose f hf hn using fun p : T =>
    (Ioo_infinite (show p.val.1 < p.val.2 from p.property.2)).exists_notMem_finite ha
  let S : Finset ℝ := insert 0 (insert 1 (finite_range f).toFinset)
  have hS (x) : x ∈ S ↔ x = 0 ∨ x = 1 ∨ ∃ p, f p = x := by simp [S,mem_range]
  have hbound (x) (hx : x ∈ S) : x ∈ I := by
    rcases (hS x).mp hx with rfl | rfl | ⟨p,rfl⟩
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨((hi p.property.1.1).1.trans (hf p).1).le,((hf p).2.trans (hi p.property.1.2).2).le⟩
  refine ⟨⟨S,by simp [S],by simp [S],hbound⟩,disjoint_left.mpr ?_,?_⟩
  · intro x hx h
    rcases (hS x).mp h with rfl | rfl | ⟨p,rfl⟩
    · exact (hi hx).1.false
    · exact (hi hx).2.false
    · exact hn p hx
  · intro x hx y hy h
    let p : T := ⟨(x,y),⟨hx,hy⟩,h⟩
    exact ⟨f p,(hS _).mpr (Or.inr (Or.inr ⟨p,rfl⟩)),hf p⟩

theorem Separates.same {A : Set ℝ} (h : G.Separates A) {x y : ℝ} (hx : x ∈ A)
    (hy : y ∈ A) (e : G.Edge) (u : x ∈ Ioo e.lo e.hi) (v : y ∈ Ioo e.lo e.hi) :
    x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · obtain ⟨z,hz,hxz,hzy⟩ := h.2 x hx y hy hl
    exact (e.gap _ hz (u.1.trans hxz) (hzy.trans v.2)).elim
  · exact he
  · obtain ⟨z,hz,hyz,hzx⟩ := h.2 y hy x hx hg
    exact (e.gap _ hz (v.1.trans hyz) (hzx.trans u.2)).elim
end Grid

namespace Position
variable {k : ℕ}
theorem separatedGrid (P : Set (Cylinder k)) (hp : P.Finite) (he : Disjoint P {p | ends p}) :
    ∃ (F : Cylinder k ≃ₜ Cylinder k) (G : Space k → Space k) (T : Grid) (e : P ↪ T.Edge),
      (∀ p, ends (F p) ↔ ends p) ∧
      (∀ p, ends p → (F p).1 = p.1) ∧
      (∀ p, coord (F.symm p) = G (coord p)) ∧
      (∀ z, z.1 ∈ Set.Ioo 0 1 → ContDiffAt ℝ ⊤ G z ∧ Function.Injective (fderiv ℝ G z)) ∧
      ∀ p : P, height (F p.val).2.val ≠ 0 ∧ (F p.val).1.val ∈ Ioo (e p).lo (e p).hi := by
  obtain ⟨F,G,hF,hfix,hG,hD,hH,hI⟩ := genericPosition P hp he
  let t := fun p : P => (F p.val).1.val
  let : Finite P := hp
  have ht : range t ⊆ Ioo 0 1 := by
    rintro _ ⟨p,rfl⟩
    have h := mt (hF p.val).mp (disjoint_left.mp he p.property)
    exact ⟨lt_of_le_of_ne (F p.val).1.property.1 (fun e => h (Or.inl (Subtype.ext e.symm))),
      lt_of_le_of_ne (F p.val).1.property.2 (fun e => h (Or.inr (Subtype.ext e)))⟩
  obtain ⟨T,hT⟩ := Grid.exists_separating _ (finite_range t) ht
  choose e he' using fun p => Grid.exists_edge (F p.val).1.property
    (disjoint_left.mp hT.1 (mem_range_self (f := t) p))
  have inj : Function.Injective e := by
    intro p q h
    exact hI (Subtype.ext (hT.same (mem_range_self p) (mem_range_self q) (e q) (h ▸ he' p) (he' q)))
  exact ⟨F,G,T,⟨e,inj⟩,hF,hfix,hG,hD,fun p => ⟨hH p,he' p⟩⟩
end Position


namespace Hemisphere
open P202.Homology.RealProjectiveHomology P202Specs.RealProjectiveHomology
variable {k : ℕ}
abbrev S (k : ℕ) := ↥(Sphere (k+1))
abbrev Label (k : ℕ) := Fin (k+1) × Bool

def flip (b : Bool) (x : S k) : S k := if b then -x else x
@[simp] theorem flip_flip (b : Bool) (x : S k) : flip b (flip b x) = x := by
  cases b <;> simp [flip]

def low (i : Fin (k+1)) (x : S k) := ∀ j, i < j → x.val j = 0
def body (a : Label k) : Set (S k) := {x | low a.1 x ∧ 0 ≤ (flip a.2 x).val a.1}
def core (a : Label k) : Set (S k) := {x | low a.1 x ∧ 0 < (flip a.2 x).val a.1}

@[simp] theorem low_flip (b : Bool) (i : Fin (k+1)) (x : S k) :
    low i (flip b x) ↔ low i x := by
  cases b <;> simp [low,flip]

def chart (a : Label k) : C(↥(Disk a.1.val), S k) where
  toFun y := flip a.2 (hemisphere k a.1.val (by omega) y)
  continuous_toFun := by
    have h : Continuous (flip (k := k) a.2) := by
      unfold flip
      split
      · exact continuous_neg
      · exact continuous_id
    exact h.comp (hemisphere k a.1.val (by omega)).continuous

theorem chart_embedding (a : Label k) : IsEmbedding (chart a) := by
  refine ((chart a).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y he
  have h := congrArg (flip a.2) he
  simp only [chart,ContinuousMap.coe_mk,flip_flip] at h
  apply Subtype.ext
  ext i
  have hi := congrArg (fun z : S k => z.val ⟨i.val,by omega⟩) h
  simpa only [hemisphere,ContinuousMap.coe_mk,hemisphereVector,PiLp.toLp_apply,dite_eq_left i.isLt] using hi

theorem low_preimage (i : Fin (k+1)) (x : S k) (hx : low i x) (hp : 0 ≤ x.val i) :
    ∃ y, hemisphere k i.val (by omega) y = x := by
  let h : i.val ≤ k := by omega
  let v : Eucl (i.val+1) := WithLp.toLp 2 (fun j => x.val (Fin.castLE (Nat.succ_le_succ h) j))
  have hv : coordinateInclusion i.val k h v = x.val := by
    ext j
    by_cases hj : j.val ≤ i.val
    · let l : Fin (i.val+1) := ⟨j.val,by omega⟩
      exact coordinateInclusion_apply _ _ h v l
    · rw [coordinateInclusion_apply_high _ _ h _ _ (by omega), hx _ (by omega)]
  have hv' : v ∈ Sphere (i.val+1) := by
    have hn := (coordinateInclusion i.val k h).norm_map v
    rw [hv] at hn
    simpa only [Metric.mem_sphere,dist_zero_right,← hn] using x.property
  let z : S i.val := ⟨v,hv'⟩
  obtain ⟨y,hy⟩ := hemisphere_top_preimage i.val z hp
  refine ⟨y,?_⟩
  rw [← sphereInclusion_hemisphere i.val k i.val h le_rfl,hy]
  exact Subtype.ext hv

theorem chart_body (a : Label k) : range (chart a) = body a := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change low _ (flip _ _) ∧ 0 ≤ (flip _ (flip _ _)).val _
    rw [low_flip,flip_flip]
    constructor
    · intro j hj
      simp [hemisphere,hemisphereVector,hj.not_gt,
        show j.val ≠ a.1.val by omega]
    · simp [hemisphere,hemisphereVector,Real.sqrt_nonneg]
  · rintro ⟨h,hp⟩
    obtain ⟨y,he⟩ := low_preimage a.1 (flip a.2 x) ((low_flip ..).mpr h) hp
    exact ⟨y,(congrArg (flip a.2) he).trans (flip_flip _ _)⟩

theorem chart_core (a : Label k) :
    range (chart a ∘ interiorInclusion _) = core a := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    have h : chart a (interiorInclusion _ y) ∈ body a := chart_body a ▸ mem_range_self _
    refine ⟨h.1,?_⟩
    simp only [Function.comp_apply,chart,ContinuousMap.coe_mk,flip_flip]
    exact hemisphere_last_pos k a.1.val (by omega) y
  · rintro ⟨hl,hp⟩
    obtain ⟨y,hy⟩ := show x ∈ range (chart a) by rw [chart_body]; exact ⟨hl,hp.le⟩
    have hn : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
    rcases hn.lt_or_eq with h | h
    · exact ⟨⟨y.val,by simpa only [Metric.mem_ball,dist_zero_right] using h⟩,hy⟩
    · rw [← hy] at hp
      simp [chart,hemisphere,hemisphereVector,h] at hp

def Below (a b : Label k) : Prop := a = b ∨ a.1 < b.1

theorem cover (x : S k) : ∃ a, x ∈ core a := by
  classical
  have hne : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    have he : x.val = 0 := by ext i; exact h i
    have hn := x.property
    simp [he,Sphere] at hn
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.univ.filter (fun l => x.val l ≠ 0))
    id ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hl : low j x := fun l h => by
    by_contra hn
    exact h.not_ge (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  rcases (Finset.mem_filter.mp hj).2.lt_or_gt with h | h
  · exact ⟨(j,true),hl,by simpa [flip] using h⟩
  · exact ⟨(j,false),hl,h⟩

theorem nonzero {x : S k} {a : Label k} (h : x ∈ core a) : x.val a.1 ≠ 0 := by
  have hp := h.2
  intro he
  unfold flip at hp
  split at hp <;> simp [he] at hp

theorem below_of_mem {a b : Label k} {x : S k} (ha : x ∈ core a) (hb : x ∈ body b) :
    Below a b := by
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · exact Or.inr h
  · left
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    change i = j at h
    subst j
    have h₁ := ha.2
    have h₂ := hb.2
    cases u <;> cases v <;> simp [flip] at h₁ h₂ ⊢ <;> linarith
  · exact (nonzero ha (hb.1 _ h)).elim

theorem core_subset (a : Label k) : core a ⊆ body a := fun _ h => ⟨h.1,h.2.le⟩

theorem body_subset {a b : Label k} (h : Below a b) : body a ⊆ body b := by
  rcases h with rfl|h
  · exact Subset.rfl
  intro x hx
  refine ⟨fun l hl => hx.1 l (h.trans hl),?_⟩
  have he := hx.1 b.1 h
  unfold flip
  split <;> simp [he]

theorem unique {a b : Label k} {x : S k} (ha : x ∈ core a) (hb : x ∈ core b) : a = b :=
  (below_of_mem ha (core_subset b hb)).resolve_right fun h =>
    nonzero hb (ha.1 _ h)

theorem top_open (b : Bool) : IsOpen (core (k := k) (Fin.last k,b)) := by
  have e : core (k := k) (Fin.last k,b) = {x | 0 < (flip b x).val (Fin.last k)} := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨fun j hj => ((Fin.le_last j).not_gt hj).elim,h⟩⟩
  rw [e]
  apply isOpen_lt continuous_const
  cases b <;> simp only [flip,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem top_of_last {x : S k} (hx : x.val (Fin.last k) ≠ 0) :
    ∃ b, x ∈ core (Fin.last k,b) := by
  obtain ⟨a,h⟩ := cover x
  have he : a.1 = Fin.last k := by
    by_contra hn
    exact hx (h.1 _ (lt_of_le_of_ne (Fin.le_last _) hn))
  exact ⟨a.2,by rwa [← he]⟩

def lift (x : Eucl k) : Eucl (k+1) := WithLp.toLp 2 (fun i =>
  if h : i.val < k then x ⟨i.val,h⟩ else Real.sqrt (1 - ‖x‖^2))

def drop (y : Eucl (k+1)) : Eucl k := WithLp.toLp 2 (fun i => y i.castSucc)

theorem drop_lift (x : Eucl k) : drop (lift x) = x := by
  ext i
  simp [drop,lift]

theorem lift_smooth {x : Eucl k} (h : ‖x‖ < 1) : ContDiffAt ℝ ⊤ lift x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  simp only [lift,PiLp.toLp_apply]
  split
  · exact contDiffAt_piLp_apply _
  · have hn : 1 - ‖x‖^2 ≠ 0 := by nlinarith [norm_nonneg x]
    exact (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt hn

theorem drop_smooth (y : Eucl (k+1)) : ContDiffAt ℝ ⊤ drop y := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  exact contDiffAt_piLp_apply _

def param (b : Bool) (x : Eucl k) := if b then -lift x else lift x
def retract (b : Bool) (y : Eucl (k+1)) := if b then drop (-y) else drop y

theorem left (b : Bool) (x : Eucl k) : retract b (param b x) = x := by
  cases b <;> simp [param,retract,drop_lift]

theorem param_smooth (b : Bool) {x : Eucl k} (h : ‖x‖ < 1) : ContDiffAt ℝ ⊤ (param b) x := by
  cases b
  · exact lift_smooth h
  · exact (lift_smooth h).neg

theorem retract_smooth (b : Bool) (y : Eucl (k+1)) : ContDiffAt ℝ ⊤ (retract b) y := by
  cases b
  · exact drop_smooth y
  · exact (drop_smooth (-y)).comp y contDiffAt_id.neg

theorem chart_eq (b : Bool) (x : ↥(Disk k)) :
    (chart (Fin.last k,b) x).val = param b x.val := by
  have e : hemisphereVector k k x = lift x.val := by
    ext i
    simp only [hemisphereVector,lift,PiLp.toLp_apply]
    split
    · rfl
    · rw [ite_eq_left (by omega)]
  cases b
  · exact e
  · exact congrArg Neg.neg e
end Hemisphere


section Assembly
variable {X E L : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Pattern
variable (D : Pattern L X)

omit [TopologicalSpace X] in
theorem finiteLabels [Finite L] : Finite (Σ n, D.Level n) := by
  apply Finite.of_injective (fun a : Σ n, D.Level n => a.2.val)
  rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩ h
  change a = b at h
  subst b
  rfl

variable {k : ℕ} {P B : Set X} {emb : X → E}
  (H : D.Rules k B P) (M : ∀ a, Fits emb P (D.core a) (D.body a) (D.dim a))

include M in
theorem levelFits (n : ℕ) (a : D.Level n) :
    Fits emb P (D.core a.val) (D.body a.val) n := by
  obtain ⟨a,rfl⟩ := a
  exact M a

@[instance_reducible] def cells
    (M : ∀ a, Fits emb P (D.core a) (D.body a) (D.dim a)) : CellStructure X where
  Cell := D.Level
  characteristic n a := (levelFits D M n a).choose

section
variable (M : ∀ a, Fits emb P (D.core a) (D.body a) (D.dim a))
theorem boundary_eq (n : ℕ) (a : D.Level n) :
    range (@boundaryMap X _ (D.cells M) n a) = D.body a.val \ D.core a.val := by
  let := D.cells M
  have r : IsEmbedding (characteristic X n a) := (levelFits D M n a).choose_spec.1
  have e : openCell X n a = D.core a.val := (levelFits D M n a).choose_spec.2.1
  have f : closedCell X n a = D.body a.val := (levelFits D M n a).choose_spec.2.2.1
  rw [← f,← e]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨⟨boundaryInclusion _ y,rfl⟩,?_⟩
    rintro ⟨z,hz⟩
    have he : interiorInclusion n z = boundaryInclusion n y := r.injective hz
    have h : z.val = y.val := congrArg Subtype.val he
    exact (Metric.mem_ball.mp z.property).ne (h.symm ▸ Metric.mem_sphere.mp y.property)
  · rintro ⟨⟨y,rfl⟩,hn⟩
    rcases (Metric.mem_closedBall.mp y.property).lt_or_eq with h | h
    · exact (hn ⟨⟨y.val,Metric.mem_ball.mpr h⟩,rfl⟩).elim
    · exact ⟨⟨y.val,Metric.mem_sphere.mpr h⟩,rfl⟩
end

include H M
variable [T2Space X] [Finite L]

omit H [T2Space X] [Finite L] in
theorem core_in (a : L) : D.core a ⊆ D.body a := by
  obtain ⟨f,_,e,r,_⟩ := M a
  rw [← e,← r]
  exact range_comp_subset_range _ _

theorem open_slice {Y : Type} [TopologicalSpace Y] (f : Y → X) (hf : Continuous f)
    (a : L) (h : ∀ y, ∃ b, D.dim b ≤ D.dim a ∧ f y ∈ D.core b) :
    IsOpen (f ⁻¹' D.core a) := by
  let J := {b // D.dim b ≤ D.dim a ∧ b ≠ a}
  have e : f ⁻¹' D.core a = (⋃ b : J, f ⁻¹' D.body b.val)ᶜ := by
    ext y
    constructor
    · intro hy he
      obtain ⟨b,hb⟩ := mem_iUnion.mp he
      exact (H.lower _ _ (H.meet a b.val _ hy hb)).elim (fun he => b.property.2 he.symm)
        b.property.1.not_gt
    · intro hy
      obtain ⟨b,hb,hm⟩ := h y
      by_cases he : b = a
      · exact he ▸ hm
      exact (hy (mem_iUnion.mpr ⟨⟨b,hb,he⟩,D.core_in M b hm⟩)).elim
  rw [e]
  refine (isClosed_iUnion_of_finite fun b => IsClosed.preimage hf ?_).isOpen_compl
  obtain ⟨g,_,_,eg,_⟩ := M b.val
  exact eg ▸ (isCompact_range g.continuous).isClosed

omit H M
@[instance_reducible] def cw (H : D.Rules k B P)
    (M : ∀ a, Fits emb P (D.core a) (D.body a) (D.dim a)) : CWStructure X := by
  letI := D.cells M
  let : Finite (Σ n, Cell X n) := D.finiteLabels
  have e (n) (a : D.Level n) : openCell X n a = D.core a.val :=
    (levelFits D M n a).choose_spec.2.1
  refine finiteRegularCW (fun n a => (levelFits D M n a).choose_spec.1) ?_ ?_ ?_
  · rintro ⟨_,⟨a,rfl⟩⟩ _ ⟨_,⟨b,rfl⟩⟩ _ hab
    apply disjoint_left.mpr
    intro x hx hy
    dsimp only at hx hy
    rw [e] at hx hy
    exact hab (by cases H.unique a b x hx hy; rfl)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha⟩ := H.cover x
    exact mem_iUnion₂.mpr ⟨D.dim a,⟨a,rfl⟩,by rw [e]; exact ha⟩
  · intro n a y _
    have hy : boundaryMap X n a y ∈ D.body a.val \ D.core a.val := by
      rw [← D.boundary_eq M n a]; exact mem_range_self _
    obtain ⟨b,hb⟩ := H.cover (boundaryMap X n a y)
    have lt := (H.lower _ _ (H.meet b a.val _ hb hy.1)).resolve_left (fun he => hy.2 (he ▸ hb))
    rw [a.property] at lt
    exact mem_iUnion.mpr ⟨D.dim b,mem_iUnion₂.mpr ⟨lt,⟨b,rfl⟩,by rw [e]; exact hb⟩⟩

include H M in
theorem assemble [SimplyConnectedSpace X] (hB : IsClosed B) :
    ∃ (_ : CWStructure X) (A : Subcomplex X), A.carrier = B ∧ Adapted k A ∧ Marked k A emb P := by
  let C := D.cw H M
  have e (n) (a : D.Level n) : openCell X n a = D.core a.val :=
    (levelFits D M n a).choose_spec.2.1
  have f (n) (a : D.Level n) : closedCell X n a = D.body a.val :=
    (levelFits D M n a).choose_spec.2.2.1
  let S := fun n => {a : D.Level n | D.rim a.val}
  have union : (⋃ n, ⋃ a : S n, openCell X n a.val) = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,a,ha⟩ := mem_iUnion₂.mp hx
      rw [e] at ha
      exact (H.bd _ _ ha).mpr a.property
    · intro hx
      obtain ⟨a,ha⟩ := H.cover x
      exact mem_iUnion₂.mpr ⟨D.dim a,⟨⟨a,rfl⟩,(H.bd _ _ ha).mp hx⟩,by rw [e]; exact ha⟩
  let A : Subcomplex X := ⟨S,fun n a h => by
    rw [union,e]
    exact closure_minimal (fun x hx => (H.bd _ _ hx).mpr h) hB⟩
  let top : D.Level (k+1) → Relative A (k+1) := fun a => ⟨a,H.top _ a.property⟩
  have inc (d : Relative A k) (c : Relative A (k+1)) :
      Incident k A d c ↔ D.face d.val.val c.val.val := by
    constructor
    · rintro ⟨y,hy⟩
      change boundaryMap X (k+1) c.val y ∈ openCell X k d.val at hy
      rw [e] at hy
      apply H.meet _ _ _ hy
      rw [← f]
      exact ⟨boundaryInclusion _ y,rfl⟩
    · intro h
      let y : ↥(OpenDisk k) := ⟨0,Metric.mem_ball_self one_pos⟩
      let x := interiorMap X k d.val y
      have hx : x ∈ openCell X k d.val := ⟨y,rfl⟩
      have hu : x ∈ D.core d.val.val := e k d.val ▸ hx
      have hh : x ∈ range (boundaryMap X (k+1) c.val) := by
        rw [D.boundary_eq M]
        refine ⟨H.nested _ _ h (D.core_in M _ hu), fun hv => ?_⟩
        have he := congrArg D.dim (H.unique _ _ _ hu hv)
        rw [d.val.property,c.val.property] at he
        omega
      obtain ⟨z,hz⟩ := hh
      exact ⟨z,show boundaryMap X (k+1) c.val z ∈ openCell X k d.val by rwa [hz]⟩
  refine ⟨C,A,union,?_,?_⟩
  · refine ⟨inferInstance,inferInstance,D.finiteLabels,?_,fun c => H.top _ c.property,
      fun n c => (levelFits D M n c).choose_spec.1,?_,?_,?_,?_,?_⟩
    · rintro n ⟨c⟩
      exact c.property ▸ H.dim c.val
    · intro n d
      obtain ⟨b,hb,h⟩ := H.pure d.val
      refine ⟨top ⟨b,hb⟩,?_⟩
      rw [f,f]
      exact H.nested _ _ h
    · intro c
      rw [e]
      apply D.open_slice H M id continuous_id
      intro x
      obtain ⟨a,ha⟩ := H.cover x
      exact ⟨a,by rw [c.val.property]; exact H.dim _,ha⟩
    · intro d c h
      rw [e]
      constructor
      · apply D.open_slice H M
        · exact (characteristic X (k+1) c.val).continuous.comp (continuous_subtype_val.subtype_mk _)
        intro y
        obtain ⟨a,ha⟩ := H.cover (boundaryMap X (k+1) c.val y)
        have hy : boundaryMap X (k+1) c.val y ∈ D.body c.val.val \ D.core c.val.val := by
          rw [← D.boundary_eq M]; exact mem_range_self _
        have hl := (H.lower _ _ (H.meet _ _ _ ha hy.1)).resolve_left (fun he => hy.2 (he ▸ ha))
        rw [c.val.property] at hl
        exact ⟨a,by rw [d.val.property]; omega,ha⟩
      · rw [D.boundary_eq M]
        intro x hx
        refine ⟨H.nested _ _ ((inc d c).mp h) (D.core_in M _ hx), fun hy => ?_⟩
        have he := congrArg D.dim (H.unique _ _ _ hx hy)
        rw [d.val.property,c.val.property] at he
        omega
    · intro d
      obtain ⟨a,b,ha,hb,hne,h⟩ := H.two d.val.val d.val.property d.property
      refine ⟨top ⟨a,ha⟩,top ⟨b,hb⟩,fun he => hne (congrArg (fun c => c.val.val) he),fun c => ?_⟩
      rw [inc,h _ c.val.property]
      apply or_congr <;> exact ⟨fun e => Subtype.ext (Subtype.ext e),fun e => congrArg (fun d => d.val.val) e⟩
    · intro a b
      refine Relation.ReflTransGen.lift (p := Adjacent k A) (r := D.Neighbors k) top ?_ a.val b.val (H.dual a.val b.val)
      intro i j h
      obtain ⟨d,hd,hn,hi,hj⟩ := h
      exact ⟨⟨⟨d,hd⟩,hn⟩,(inc _ _).mpr hi,(inc _ _).mpr hj⟩
  · apply markedOfCenters
    intro p
    obtain ⟨a,ha,hp⟩ := H.marks p.val p.property
    exact ⟨top ⟨a,ha⟩,(levelFits D M _ ⟨a,ha⟩).choose_spec.2.2.2 p.val p.property hp⟩
end Pattern
end Assembly

namespace Prism
open Hemisphere Position
variable {k : ℕ} {T : Grid}
abbrev Slot (T : Grid) := (↥T.cuts) ⊕ T.Edge
abbrev Tile (k : ℕ) (T : Grid) := Slot T × Label k

def rank : Slot T → ℕ
  | .inl _ => 0
  | .inr _ => 1

def inside : Slot T → Set ℝ
  | .inl i => {i.val}
  | .inr e => Ioo e.lo e.hi

def whole : Slot T → Set ℝ
  | .inl i => {i.val}
  | .inr e => Icc e.lo e.hi

def side : Slot T → Prop
  | .inl i => i.val = 0 ∨ i.val = 1
  | .inr _ => False

def sub : Slot T → Slot T → Prop
  | .inl i, .inl j => i = j
  | .inl i, .inr e => i.val ∈ Icc e.lo e.hi
  | .inr _, .inl _ => False
  | .inr e, .inr f => e = f

theorem lower {a b : Slot T} (h : sub a b) : a = b ∨ rank a < rank b := by
  cases a <;> cases b <;> simp_all [sub,rank]

theorem nested {a b : Slot T} (h : sub a b) : whole a ⊆ whole b := by
  cases a <;> cases b <;> simp_all [sub,whole]

theorem meet {a b : Slot T} {x : ℝ} (ha : x ∈ inside a) (hb : x ∈ whole b) : sub a b := by
  cases a with
  | inl i =>
    have e : x = i.val := ha
    subst x
    cases b
    · exact Subtype.ext hb
    · exact hb
  | inr e =>
    change x ∈ Ioo e.lo e.hi at ha
    cases b with
    | inl i =>
      have h : x = i.val := hb
      subst x
      exact e.gap _ i.property ha.1 ha.2
    | inr f =>
      change x ∈ Icc f.lo f.hi at hb
      exact Grid.Edge.eq_of_cross (ha.1.trans_le hb.2) (hb.1.trans_lt ha.2)

theorem uniq {a b : Slot T} {x : ℝ} (ha : x ∈ inside a) (hb : x ∈ inside b) : a = b := by
  have hs (c : Slot T) : inside c ⊆ whole c := by
    cases c
    · exact Subset.rfl
    · exact Ioo_subset_Icc_self
  exact (lower (meet ha (hs b hb))).resolve_right fun h =>
    (lower (meet hb (hs a ha))).elim (fun e => h.ne (congrArg rank e.symm)) h.not_gt

theorem slot_side {s : Slot T} {x : ℝ} (h : x ∈ inside s) : (x = 0 ∨ x = 1) ↔ side s := by
  cases s with
  | inl i => rw [show x = i.val from h]; rfl
  | inr e =>
    change e.lo < x ∧ x < e.hi at h
    exact iff_of_false (not_or.mpr ⟨((T.bounds _ e.left).1.trans_lt h.1).ne',
      (h.2.trans_le (T.bounds _ e.right).2).ne⟩) id

theorem slot_cover (x : I) : ∃ a : Slot T, x.val ∈ inside a := by
  by_cases h : x.val ∈ T.cuts
  · exact ⟨.inl ⟨_,h⟩,rfl⟩
  obtain ⟨e,he⟩ := Grid.exists_edge x.property h
  exact ⟨.inr e,he⟩

theorem slot_pure (s : Slot T) : ∃ e : T.Edge, sub s (.inr e) := by
  cases s with
  | inr e => exact ⟨e,rfl⟩
  | inl i =>
    rcases (T.bounds _ i.property).2.lt_or_eq with h|h
    · obtain ⟨e,he⟩ := Grid.rightEdge i.property h
      exact ⟨e,show i.val ∈ Icc e.lo e.hi by rw [← he]; exact ⟨le_rfl,e.lt.le⟩⟩
    · obtain ⟨e,he⟩ := Grid.leftEdge i.property (by rw [h]; exact zero_lt_one)
      exact ⟨e,show i.val ∈ Icc e.lo e.hi by rw [← he]; exact ⟨e.lt.le,le_rfl⟩⟩

def pattern (T : Grid) (F : Cylinder k ≃ₜ Cylinder k) : Pattern (Tile k T) (Cylinder k) where
  dim a := a.2.1.val + rank a.1
  core a := {x | (F x).1.val ∈ inside a.1 ∧ (F x).2 ∈ core a.2}
  body a := {x | (F x).1.val ∈ whole a.1 ∧ (F x).2 ∈ body a.2}
  face a b := sub a.1 b.1 ∧ Below a.2 b.2
  rim a := side a.1

def tile (k : ℕ) (e : T.Edge) (b : Bool) : Tile k T := (.inr e,Fin.last k,b)

variable (F : Cylinder k ≃ₜ Cylinder k)

def top (e : T.Edge) (b : Bool) : (pattern T F).Level (k+1) := ⟨tile k e b,rfl⟩

theorem top_cases (a : Tile k T) (h : (pattern T F).dim a = k+1) :
    ∃ e b, a = tile k e b := by
  obtain ⟨s,i,b⟩ := a
  cases s with
  | inl j => change i.val + 0 = k+1 at h; omega
  | inr e =>
    change i.val + 1 = k+1 at h
    have he : i = Fin.last k := Fin.ext (by simp; omega)
    subst i
    exact ⟨e,b,rfl⟩

theorem two (d : Tile k T) (hd : (pattern T F).dim d = k) (hn : ¬ (pattern T F).rim d) :
    ∃ a b, (pattern T F).dim a = k+1 ∧ (pattern T F).dim b = k+1 ∧ a ≠ b ∧
      ∀ c, (pattern T F).dim c = k+1 → ((pattern T F).face d c ↔ c = a ∨ c = b) := by
  obtain ⟨s,i,b⟩ := d
  cases s with
  | inl j =>
    change i.val + 0 = k at hd
    have hi : i = Fin.last k := Fin.ext (by simp; omega)
    subst i
    change ¬ (j.val = 0 ∨ j.val = 1) at hn
    obtain ⟨h₀,h₁⟩ := T.bounds _ j.property
    obtain ⟨e,f,hef,h⟩ := Grid.two_edges j.property
      ⟨lt_of_le_of_ne h₀ (fun he => hn (.inl he.symm)),lt_of_le_of_ne h₁ (fun he => hn (.inr he))⟩
    refine ⟨tile k e b,tile k f b,rfl,rfl,by simp [tile,hef],?_⟩
    intro c hc
    obtain ⟨g,u,rfl⟩ := top_cases F c hc
    simp only [pattern,tile,sub,Below,lt_self_iff_false,or_false,Prod.mk.injEq,
      Sum.inr.injEq,true_and,h g]
    grind
  | inr e =>
    change i.val + 1 = k at hd
    have hi : i < Fin.last k := by rw [Fin.lt_def,Fin.val_last]; omega
    refine ⟨tile k e false,tile k e true,rfl,rfl,by simp [tile],?_⟩
    intro c hc
    obtain ⟨f,u,rfl⟩ := top_cases F c hc
    cases u <;> simp [pattern,tile,sub,Below,hi,eq_comm]

theorem edge_step (e f : T.Edge) (b : Bool) (h : e.hi = f.lo) :
    (pattern T F).Neighbors k (top F e b) (top F f b) := by
  have hp := (T.bounds _ e.left).1.trans_lt e.lt
  have hq : e.hi < 1 := by rw [h]; exact f.lt.trans_le (T.bounds _ f.right).2
  refine ⟨(.inl ⟨e.hi,e.right⟩,Fin.last k,b),rfl,
    not_or.mpr ⟨hp.ne',hq.ne⟩,⟨⟨e.lt.le,le_rfl⟩,.inl rfl⟩,?_,.inl rfl⟩
  change e.hi ∈ Icc f.lo f.hi
  rw [h]
  exact ⟨le_rfl,f.lt.le⟩

theorem dual (hk : 0 < k) (a b : (pattern T F).Level (k+1)) :
    Relation.ReflTransGen ((pattern T F).Neighbors k) a b := by
  obtain ⟨e,u,he⟩ := top_cases F a.val a.property
  obtain ⟨f,v,hf⟩ := top_cases F b.val b.property
  rw [show a = top F e u from Subtype.ext he,show b = top F f v from Subtype.ext hf]
  have h : Relation.ReflTransGen ((pattern T F).Neighbors k) (top F e u) (top F f u) := by
    refine Relation.ReflTransGen.lift (p := (pattern T F).Neighbors k) (r := Grid.Touch)
      (fun r => top F r u) ?_ e f (Grid.linked e f)
    intro i j hij
    rcases hij with h|h
    · exact edge_step F i j u h
    obtain ⟨d,hd,hn,hj,hi⟩ := edge_step F j i u h
    exact ⟨d,hd,hn,hi,hj⟩
  let l : Fin (k+1) := ⟨k-1,by omega⟩
  have hl : l < Fin.last k := by rw [Fin.lt_def,Fin.val_last]; dsimp [l]; omega
  exact h.tail ⟨(.inr f,l,true),Nat.sub_add_cancel hk,id,⟨rfl,.inr hl⟩,rfl,.inr hl⟩

theorem rules (hk : 0 < k) (hF : ∀ p, ends (F p) ↔ ends p)
    (P : Set (Cylinder k)) (m : P ↪ T.Edge)
    (hm : ∀ p : P, height (F p.val).2.val ≠ 0 ∧ (F p.val).1.val ∈ Ioo (m p).lo (m p).hi) :
    (pattern T F).Rules k {p | ends p} P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,two F,dual F hk,?_⟩
  · intro x
    obtain ⟨s,hs⟩ := slot_cover (T := T) (F x).1
    obtain ⟨a,ha⟩ := Hemisphere.cover (F x).2
    exact ⟨(s,a),hs,ha⟩
  · intro a b x ha hb
    exact Prod.ext (uniq ha.1 hb.1) (Hemisphere.unique ha.2 hb.2)
  · intro a b x ha hb
    exact ⟨meet ha.1 hb.1,below_of_mem ha.2 hb.2⟩
  · intro a b hab x hx
    exact ⟨nested hab.1 hx.1,body_subset hab.2 hx.2⟩
  · intro a b hab
    change a = b ∨ a.2.1.val + rank a.1 < b.2.1.val + rank b.1
    rcases lower hab.1 with h|h <;> rcases hab.2 with g|g
    · exact Or.inl (Prod.ext h g)
    · rw [h]; exact Or.inr (Nat.add_lt_add_right g _)
    · rw [g]; exact Or.inr (Nat.add_lt_add_left h _)
    · exact Or.inr (Nat.add_lt_add g h)
  · intro a x h
    change ends x ↔ side a.1
    rw [← hF,← slot_side h.1]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  · intro a ha
    obtain ⟨e,b,rfl⟩ := top_cases F a ha
    exact id
  · rintro ⟨s,i,b⟩
    change i.val + rank s ≤ k+1
    cases s <;> simp only [rank] <;> omega
  · rintro ⟨s,i,b⟩
    obtain ⟨e,he⟩ := slot_pure s
    refine ⟨tile k e b,rfl,he,?_⟩
    rcases (Fin.le_last i).lt_or_eq with hi|hi
    · exact Or.inr hi
    · exact Or.inl (Prod.ext hi rfl)
  · intro p hp
    obtain ⟨b,hb⟩ := top_of_last (hm ⟨p,hp⟩).1
    exact ⟨tile k (m ⟨p,hp⟩) b,rfl,(hm ⟨p,hp⟩).2,hb⟩

theorem marked_tile (P : Set (Cylinder k)) (m : P ↪ T.Edge)
    (hm : ∀ p : P, height (F p.val).2.val ≠ 0 ∧ (F p.val).1.val ∈ Ioo (m p).lo (m p).hi)
    (a : Tile k T) (p : P) (hp : p.val ∈ (pattern T F).core a) :
    ∃ b, a = tile k (m p) b := by
  obtain ⟨b,hb⟩ := top_of_last (hm p).1
  have he : a.1 = .inr (m p) := uniq hp.1 (hm p).2
  exact ⟨b,Prod.ext he (Hemisphere.unique hp.2 hb)⟩

theorem one_mark (P : Set (Cylinder k)) (m : P ↪ T.Edge)
    (hm : ∀ p : P, height (F p.val).2.val ≠ 0 ∧ (F p.val).1.val ∈ Ioo (m p).lo (m p).hi)
    (a : Tile k T) : (P ∩ (pattern T F).core a).Subsingleton := by
  intro p hp q hq
  obtain ⟨b,hb⟩ := marked_tile F P m hm a ⟨p,hp.1⟩ hp.2
  obtain ⟨c,hc⟩ := marked_tile F P m hm a ⟨q,hq.1⟩ hq.2
  exact congrArg Subtype.val (m.injective (Sum.inr.inj (congrArg Prod.fst (hb.symm.trans hc))))
end Prism

theorem convexCentered {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : Eucl n ≃L[ℝ] E) {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s)
    (p : E) (hp : p ∈ interior s) :
    ∃ (f : C(↥(Disk n),E)) (g : Eucl n → E),
      IsEmbedding f ∧ range f = s ∧ range (f ∘ interiorInclusion n) = interior s ∧
      g 0 = p ∧ ContDiffAt ℝ ⊤ g 0 ∧ Function.Injective (fderiv ℝ g 0) ∧
      ∀ᶠ v in 𝓝 (0 : Eucl n), ∀ h : v ∈ Disk n, f ⟨v,h⟩ = g v := by
  let A := L.toHomeomorph.trans (Homeomorph.addRight p)
  obtain ⟨r,hr⟩ := (A.isCompact_preimage.mpr hs).isBounded.subset_closedBall 0
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let G : Eucl n ≃ₜ E := (Homeomorph.smulOfNeZero R hR.ne').trans A
  have hg : G 0 = p := by change L (R • 0) + p = p; simp
  have hv : Convex ℝ (G ⁻¹' s) :=
    ((hc.translate_preimage_left p).linear_preimage L.toLinearEquiv.toLinearMap).smul_preimage R
  have h0 : G ⁻¹' s ∈ 𝓝 0 := by
    rw [← mem_interior_iff_mem_nhds,← G.preimage_interior,mem_preimage,hg]
    exact hp
  have hb : G ⁻¹' s ⊆ Disk n := by
    intro x hx
    have h : R • x ∈ Metric.closedBall 0 r := hr hx
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le] at h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (mul_le_mul_iff_right₀ hR).mp (by rw [mul_one]; exact h.trans (le_max_right _ _))
  obtain ⟨f,he,hs',hi,hf⟩ := convexParametrization _ hv h0 (hs.isClosed.preimage G.continuous) hb
  refine ⟨⟨G ∘ f,G.continuous.comp f.continuous⟩,G,G.isEmbedding.comp he,?_,?_,hg,?_,?_,?_⟩
  · exact (range_comp G f).trans (by rw [hs',G.image_preimage])
  · exact (range_comp G (f ∘ interiorInclusion n)).trans
      (by rw [hi,← G.preimage_interior,G.image_preimage])
  · change ContDiffAt ℝ ⊤ (fun x => L (R • x) + p) 0
    fun_prop
  · have hd : HasFDerivAt (G : Eucl n → E)
        (L.toContinuousLinearMap.comp (R • ContinuousLinearMap.id ℝ (Eucl n))) 0 :=
      (L.toContinuousLinearMap.hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) _).const_smul R)).add_const p
    rw [hd.fderiv]
    exact fun x y h => (smul_right_injective _ hR.ne') (L.injective h)
  · filter_upwards [hf] with v hv' using fun h => congrArg G (hv' h)

namespace Prism
open Hemisphere Position
variable {k : ℕ}
def boxMap (b : Bool) (y : ℝ × Eucl k) : Space k := (y.1,param b y.2)

theorem boxMap_smooth (b : Bool) {y : ℝ × Eucl k} (h : ‖y.2‖ < 1) :
    ContDiffAt ℝ ⊤ (boxMap b) y ∧ Function.Injective (fderiv ℝ (boxMap b) y) := by
  let J := fun z : Space k => (z.1,retract b z.2)
  have hj : ContDiffAt ℝ ⊤ J (boxMap b y) :=
    contDiffAt_fst.prodMk ((retract_smooth b _).comp _ contDiffAt_snd)
  have hb : ContDiffAt ℝ ⊤ (boxMap b) y :=
    contDiffAt_fst.prodMk ((param_smooth b h).comp _ contDiffAt_snd)
  refine ⟨hb,?_⟩
  have he : J ∘ boxMap (k := k) b = id := by
    funext v; exact Prod.ext rfl (left b v.2)
  have e := fderiv_comp y (hj.differentiableAt (by simp)) (hb.differentiableAt (by simp))
  rw [he,fderiv_id] at e
  intro x z hx
  exact (DFunLike.congr_fun e x).trans ((congrArg (fderiv ℝ J (boxMap b y)) hx).trans
    (DFunLike.congr_fun e z).symm)
end Prism

namespace Prism
open Hemisphere Position
variable {k : ℕ} {T : Grid} (F : Cylinder k ≃ₜ Cylinder k)

theorem slab_chart (e : T.Edge) (a : Label k) (p : ℝ × Eucl a.1.val)
    (hp : p ∈ Ioo e.lo e.hi ×ˢ OpenDisk a.1.val) :
    ∃ (f : C(↥(Disk (a.1.val+1)),Cylinder k)) (g : Eucl (a.1.val+1) → ℝ × Eucl a.1.val),
      IsEmbedding f ∧
      range (f ∘ interiorInclusion _) = (pattern T F).core (.inr e,a) ∧
      range f = (pattern T F).body (.inr e,a) ∧
      g 0 = p ∧ ContDiffAt ℝ ⊤ g 0 ∧ Function.Injective (fderiv ℝ g 0) ∧
      ∀ᶠ v in 𝓝 (0 : Eucl (a.1.val+1)), ∀ h : v ∈ Disk (a.1.val+1),
        (F (f ⟨v,h⟩)).1.val = (g v).1 ∧
        ∃ w : ↥(Disk a.1.val), w.val = (g v).2 ∧ (F (f ⟨v,h⟩)).2 = chart a w := by
  let n := a.1.val
  let L : Eucl (n+1) ≃L[ℝ] (ℝ × Eucl n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Eucl,Module.finrank_prod,add_comm])
  let s := Icc e.lo e.hi ×ˢ Disk n
  have hi : interior s = Ioo e.lo e.hi ×ˢ OpenDisk n := by
    unfold s; rw [interior_prod_eq,interior_Icc,Disk,interior_closedBall _ one_ne_zero]
  have hc : Convex ℝ s := (convex_Icc e.lo e.hi).prod (convex_closedBall _ _)
  obtain ⟨u,g,hu,hr,ho,hg,hc',hd,he⟩ := convexCentered L
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hc p (hi.symm ▸ hp)
  rw [hi] at ho
  have hm (v) : u v ∈ s := by change u v ∈ Icc e.lo e.hi ×ˢ Metric.closedBall 0 1; rw [← hr]; exact mem_range_self _
  let t : ↥(Disk (n+1)) → I := fun v => ⟨(u v).1,
    (T.bounds _ e.left).1.trans (hm v).1.1,(hm v).1.2.trans (T.bounds _ e.right).2⟩
  let w : ↥(Disk (n+1)) → ↥(Disk n) := fun v => ⟨(u v).2,(hm v).2⟩
  let f : C(↥(Disk (n+1)),Cylinder k) := ⟨fun v => F.symm (t v,chart a (w v)),
    F.symm.continuous.comp ((u.continuous.fst.subtype_mk _).prodMk
      ((chart a).continuous.comp (u.continuous.snd.subtype_mk _)))⟩
  have hf (v) : F (f v) = (t v,chart a (w v)) := F.apply_symm_apply _
  refine ⟨f,g,(f.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_,hg,hc',hd,?_⟩
  · intro x y h
    have hxy := congrArg F h
    rw [hf,hf] at hxy
    obtain ⟨ht,hw⟩ := Prod.mk.inj hxy
    exact hu.injective (Prod.ext (congrArg Subtype.val ht)
      (congrArg Subtype.val ((chart_embedding a).injective hw)))
  · ext x
    change x ∈ range (f ∘ interiorInclusion (n+1)) ↔
      (F x).1.val ∈ Ioo e.lo e.hi ∧ (F x).2 ∈ core a
    rw [← chart_core]
    constructor
    · rintro ⟨v,rfl⟩
      have hv : u (interiorInclusion _ v) ∈ Ioo e.lo e.hi ×ˢ OpenDisk n :=
        ho ▸ mem_range_self v
      rw [Function.comp_apply,hf]
      exact ⟨hv.1,⟨⟨_,hv.2⟩,rfl⟩⟩
    · rintro ⟨ht,y,hy⟩
      obtain ⟨v,hv⟩ := show ((F x).1.val,y.val) ∈ range (u ∘ interiorInclusion _) by
        rw [ho]; exact ⟨ht,y.property⟩
      refine ⟨v,F.injective ?_⟩
      rw [Function.comp_apply,hf]
      refine Prod.ext (Subtype.ext (congrArg Prod.fst hv)) ?_
      exact (congrArg (chart a) (show w (interiorInclusion _ v) = interiorInclusion _ y from
        Subtype.ext (congrArg Prod.snd hv))).trans hy
  · ext x
    change x ∈ range f ↔ (F x).1.val ∈ Icc e.lo e.hi ∧ (F x).2 ∈ body a
    rw [← chart_body]
    constructor
    · rintro ⟨v,rfl⟩
      rw [hf]
      exact ⟨(hm v).1,w v,rfl⟩
    · rintro ⟨ht,y,hy⟩
      obtain ⟨v,hv⟩ := show ((F x).1.val,y.val) ∈ range u by rw [hr]; exact ⟨ht,y.property⟩
      refine ⟨v,F.injective ?_⟩
      rw [hf]
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hv))
        ((congrArg (chart a) (show w v = y from Subtype.ext (congrArg Prod.snd hv))).trans hy)
  · filter_upwards [he] with v hv h
    rw [hf]
    exact ⟨congrArg Prod.fst (hv h),w _,congrArg Prod.snd (hv h),rfl⟩

theorem slice_chart (j : ↥T.cuts) (a : Label k) :
    ∃ f : C(↥(Disk a.1.val),Cylinder k), IsEmbedding f ∧
      range (f ∘ interiorInclusion _) = (pattern T F).core (.inl j,a) ∧
      range f = (pattern T F).body (.inl j,a) := by
  let t : I := ⟨_,T.bounds _ j.property⟩
  let f : C(↥(Disk a.1.val),Cylinder k) := ⟨fun v => F.symm (t,chart a v),
    F.symm.continuous.comp (continuous_const.prodMk (chart a).continuous)⟩
  have hf (v) : F (f v) = (t,chart a v) := F.apply_symm_apply _
  refine ⟨f,(f.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_⟩
  · intro x y h
    have he := congrArg F h
    rw [hf,hf] at he
    exact (chart_embedding a).injective (Prod.mk.inj he).2
  · ext x
    change _ ↔ (F x).1.val = j.val ∧ (F x).2 ∈ core a
    rw [← chart_core]
    constructor
    · rintro ⟨v,rfl⟩; rw [Function.comp_apply,hf]; exact ⟨rfl,v,rfl⟩
    · rintro ⟨h,v,hv⟩
      exact ⟨v,F.injective ((hf _).trans (Prod.ext (Subtype.ext h.symm) hv))⟩
  · ext x
    change _ ↔ (F x).1.val = j.val ∧ (F x).2 ∈ body a
    rw [← chart_body]
    constructor
    · rintro ⟨v,rfl⟩; rw [hf]; exact ⟨rfl,v,rfl⟩
    · rintro ⟨h,v,hv⟩
      exact ⟨v,F.injective ((hf _).trans (Prod.ext (Subtype.ext h.symm) hv))⟩

theorem fit_empty (P : Set (Cylinder k)) (a : Tile k T)
    (ha : ¬ (P ∩ (pattern T F).core a).Nonempty) :
    Fits coord P ((pattern T F).core a) ((pattern T F).body a) ((pattern T F).dim a) := by
  obtain ⟨s,a⟩ := a
  cases s with
  | inl j =>
    obtain ⟨f,he,ho,hc⟩ := slice_chart F j a
    exact ⟨f,he,ho,hc,fun p hp hu => (ha ⟨p,hp,hu⟩).elim⟩
  | inr e =>
    obtain ⟨t,ht,h'⟩ := exists_between e.lt
    obtain ⟨f,_,he,ho,hc,_⟩ := slab_chart F e a (t,0) ⟨⟨ht,h'⟩, Metric.mem_ball_self one_pos⟩
    exact ⟨f,he,ho,hc,fun p hp hu => (ha ⟨p,hp,hu⟩).elim⟩

theorem fit_marked (P : Set (Cylinder k)) (e : T.Edge) (b : Bool)
    (p : Cylinder k) (hp : p ∈ P ∩ (pattern T F).core (tile k e b))
    (hu : (P ∩ (pattern T F).core (tile k e b)).Subsingleton)
    (G : Space k → Space k) (hG : ∀ p, coord (F.symm p) = G (coord p))
    (hD : ∀ z, z.1 ∈ Set.Ioo 0 1 → ContDiffAt ℝ ⊤ G z ∧ Function.Injective (fderiv ℝ G z)) :
    Fits coord P ((pattern T F).core (tile k e b)) ((pattern T F).body (tile k e b)) (k+1) := by
  have ht : (F p).1.val ∈ Ioo e.lo e.hi := hp.2.1
  obtain ⟨x,hx⟩ := show (F p).2 ∈ range (chart (Fin.last k,b) ∘ interiorInclusion _) by
    rw [chart_core]; exact hp.2.2
  let z : ℝ × Eucl k := ((F p).1.val,x.val)
  obtain ⟨f,g,he,ho,hc,hg,hs,hi,hh⟩ := slab_chart F e (Fin.last k,b) z ⟨ht,x.property⟩
  refine ⟨f,he,ho,hc,?_⟩
  intro q hq hq'
  have heq : q = p := hu ⟨hq,hq'⟩ hp
  subst q
  have hz : ‖(g 0).2‖ < 1 := by
    rw [hg]; simpa only [Metric.mem_ball,dist_zero_right] using x.property
  have htime : (boxMap b (g 0)).1 ∈ Ioo (0:ℝ) 1 := by
    rw [hg]; exact ⟨(T.bounds _ e.left).1.trans_lt ht.1,ht.2.trans_le (T.bounds _ e.right).2⟩
  obtain ⟨hb,hbi⟩ := boxMap_smooth b hz
  obtain ⟨hd,hdi⟩ := hD _ htime
  constructor
  · obtain ⟨h₁,w,hw,h₂⟩ := hh.self_of_nhds (Metric.mem_closedBall_self zero_le_one)
    rw [hg] at h₁ hw
    apply F.injective
    refine Prod.ext (Subtype.ext h₁) ?_
    rw [h₂,show w = interiorInclusion k x from Subtype.ext hw]
    exact hx
  refine ⟨G ∘ boxMap b ∘ g,hd.comp 0 (hb.comp 0 hs),?_,?_⟩
  · have he₁ := fderiv_comp 0 (g := G) (f := boxMap b ∘ g)
      (hd.differentiableAt (by simp)) ((hb.comp 0 hs).differentiableAt (by simp))
    rw [he₁,fderiv_comp 0 (hb.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
    exact hdi.comp (hbi.comp hi)
  · filter_upwards [hh] with v hv h
    obtain ⟨h₁,w,hw,h₂⟩ := hv h
    have hz' : coord (F (f ⟨v,h⟩)) = boxMap b (g v) := by
      refine Prod.ext h₁ ?_
      change (F (f ⟨v,h⟩)).2.val = param b (g v).2
      rw [h₂,chart_eq,hw]
    exact (congrArg G hz').symm.trans ((hG _).symm.trans (by rw [F.symm_apply_apply]))

end Prism

section Transfer
variable {X Y E V L : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : X → E} {v : Y → V} {B P U W : Set X} {n k : ℕ}

theorem Fits.transfer (e : X ≃ₜ Y) (h : Fits u P U W n)
    (g : E → V) (hg : ∀ x, v (e x) = g (u x))
    (hs : ∀ x ∈ P, ContDiffAt ℝ ⊤ g (u x) ∧ Function.Injective (fderiv ℝ g (u x))) :
    Fits v (e '' P) (e '' U) (e '' W) n := by
  obtain ⟨f,hf,ho,hc,hm⟩ := h
  refine ⟨⟨e ∘ f,e.continuous.comp f.continuous⟩,e.isEmbedding.comp hf,?_,?_,?_⟩
  · exact (range_comp e (f ∘ interiorInclusion n)).trans (congrArg (e '' ·) ho)
  · exact (range_comp e f).trans (congrArg (e '' ·) hc)
  rintro _ ⟨x,hx,rfl⟩ h₁
  obtain ⟨he,a,ha,hi,hl⟩ := hm x hx (e.injective.mem_set_image.mp h₁)
  have hz : a 0 = u x := (hl.self_of_nhds (Metric.mem_closedBall_self zero_le_one)).trans
    (congrArg u he)
  have h₂ := hs x hx
  rw [← hz] at h₂
  refine ⟨congrArg e he,g ∘ a,h₂.1.comp _ ha,?_,?_⟩
  · rw [fderiv_comp _ (h₂.1.differentiableAt (by simp)) (ha.differentiableAt (by simp))]
    exact h₂.2.comp hi
  · filter_upwards [hl] with z h h'
    exact (congrArg g (h h')).trans (hg _).symm

def Pattern.transport (D : Pattern L X) (e : X ≃ₜ Y) : Pattern L Y :=
  ⟨D.dim,fun a => e '' D.core a,fun a => e '' D.body a,D.face,D.rim⟩

theorem Pattern.Rules.transport {D : Pattern L X} (H : D.Rules k B P) (e : X ≃ₜ Y) :
    (D.transport e).Rules k (e '' B) (e '' P) := by
  refine ⟨?_,?_,?_,fun a b h => image_mono (H.nested a b h),H.lower,?_,H.top,H.dim,
    H.pure,H.two,H.dual,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨a,ha⟩ := H.cover x
    exact ⟨a,x,ha,rfl⟩
  · rintro a b _ ⟨x,hx,rfl⟩ h
    exact H.unique a b x hx (e.injective.mem_set_image.mp h)
  · rintro a b _ ⟨x,hx,rfl⟩ h
    exact H.meet a b x hx (e.injective.mem_set_image.mp h)
  · rintro a _ ⟨x,hx,rfl⟩
    exact e.injective.mem_set_image.trans (H.bd a x hx)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,h,ha⟩ := H.marks x hx
    exact ⟨a,h,x,ha,rfl⟩

theorem cylinderImage {Y V : Type} [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hk : 2 ≤ k) (e : Cylinder k ≃ₜ Y)
    (v : Y → V) (g : Position.Space k → V)
    (hg : ∀ x, v (e x) = g (Position.coord x))
    (hs : ∀ x, ContDiffAt ℝ ⊤ g (Position.coord x) ∧
      Function.Injective (fderiv ℝ g (Position.coord x))) :
    Present k v (e '' {p | Position.ends p}) := by
  intro Q hQ hdis
  let P := e ⁻¹' Q
  have hp : P.Finite := hQ.preimage e.injective.injOn
  have he : Disjoint P {p | Position.ends p} := disjoint_left.mpr fun x hx h =>
    disjoint_left.mp hdis hx ⟨x,h,rfl⟩
  obtain ⟨F,G,T,m,hF,_,hG,hD,hm⟩ := Position.separatedGrid P hp he
  let : SimplyConnectedSpace (Cylinder k) := cylinderSimplyConnected k hk
  let : SimplyConnectedSpace Y := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have fit (a : Prism.Tile k T) :
      Fits Position.coord P ((Prism.pattern T F).core a)
        ((Prism.pattern T F).body a) ((Prism.pattern T F).dim a) := by
    by_cases h : (P ∩ (Prism.pattern T F).core a).Nonempty
    · obtain ⟨p,hP,hc⟩ := h
      obtain ⟨b,rfl⟩ := Prism.marked_tile F P m hm a ⟨p,hP⟩ hc
      exact Prism.fit_marked F P _ b p ⟨hP,hc⟩ (Prism.one_mark F P m hm _) G hG hD
    exact Prism.fit_empty F P a h
  have hB : IsClosed {p : Cylinder k | Position.ends p} :=
    (isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_fst continuous_const)
  have res := ((Prism.pattern T F).transport e).assemble
    ((Prism.rules F (by omega) hF P m hm).transport e)
    (fun a => (fit a).transfer e g hg (fun x _ => hs x)) (e.isClosedMap _ hB)
  rw [show e '' P = Q from e.image_preimage Q] at res
  exact res
end Transfer

theorem cylindersExist : cylinders := by
  intro k hk _
  have h := cylinderImage (k := k) (by omega) (Homeomorph.refl _) Position.coord id
    (fun _ => rfl) (fun x => ⟨contDiffAt_id, by rw [fderiv_id]; exact Function.injective_id⟩)
  rw [show (Homeomorph.refl (Cylinder k) : Cylinder k → Cylinder k) = id from rfl,image_id] at h
  exact h



namespace Band
open Position
open scoped RealInnerProductSpace
variable {k : ℕ}
abbrev Ambient (k : ℕ) := Eucl (k+2)
abbrev World (k : ℕ) := ↥(Sphere (k+2))

def north (k : ℕ) : World k :=
  ⟨EuclideanSpace.single (Fin.last _) 1,by simp [Sphere]⟩

theorem poles_dist : dist (north k) (-north k) = 2 := by
  change dist (north k).val (-(north k).val) = _
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul]
  simp [north]

def holes (k : ℕ) : Holes k 2 where
  pole i := if i = 0 then north k else -north k
  radius _ := 1/2
  small _ := by constructor <;> norm_num
  apart := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [poles_dist,dist_comm (-north k)]

theorem dist_sq (x : World k) :
    dist x (north k) ^ 2 = 2 - 2 * height x.val ∧
    dist x (-north k) ^ 2 = 2 + 2 * height x.val := by
  have h : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  change dist x.val (north k).val ^ 2 = _ ∧ dist x.val (-(north k).val) ^ 2 = _
  simp only [dist_eq_norm,norm_sub_sq_real,h,norm_neg,inner_neg_right]
  constructor <;> simp [north,EuclideanSpace.inner_single_right,height] <;> ring

theorem domain_eq (x : World k) :
    x ∈ (holes k).domain ↔ height x.val ∈ Icc (-(7/8:ℝ)) (7/8) := by
  obtain ⟨h₁,h₂⟩ := dist_sq x
  have hn := dist_nonneg (x := x) (y := north k)
  have hs := dist_nonneg (x := x) (y := -north k)
  change (∀ i : Fin 2, 1/2 ≤ dist x (if i = 0 then north k else -north k)) ↔ _
  rw [Fin.forall_fin_two]
  norm_num only [zero_ne_one,one_ne_zero,ite_true,ite_false,mem_Icc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith

theorem rim_eq (x : (holes k).domain) :
    x ∈ (holes k).rim ↔ height x.val.val = -(7/8:ℝ) ∨ height x.val.val = 7/8 := by
  obtain ⟨h₁,h₂⟩ := dist_sq x.val
  have hn := dist_nonneg (x := x.val) (y := north k)
  have hs := dist_nonneg (x := x.val) (y := -north k)
  change (∃ i : Fin 2, dist x.val (if i = 0 then north k else -north k) = 1/2) ↔ _
  rw [Fin.exists_fin_two]
  norm_num only [one_ne_zero,ite_true,ite_false]
  rw [or_comm]
  exact or_congr (by constructor <;> intro h <;> nlinarith)
    (by constructor <;> intro h <;> nlinarith)

def lat (t : ℝ) := 7/4 * t - 7/8
def rad (s : ℝ) := Real.sqrt (1 - s^2)
def join (s : ℝ) (y : Eucl (k+1)) : Ambient k :=
  WithLp.toLp 2 (Fin.lastCases s (fun i => y i))

@[simp] theorem height_join (s : ℝ) (y : Eucl (k+1)) : height (join s y) = s := by
  simp [height,join]

@[simp] theorem drop_join (s : ℝ) (y : Eucl (k+1)) : Hemisphere.drop (join s y) = y := by
  ext i; simp [join,Hemisphere.drop]

theorem join_drop (x : Ambient k) : join (height x) (Hemisphere.drop x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join,height,Hemisphere.drop]

theorem norm_eq (x : Ambient k) : ‖x‖^2 = ‖Hemisphere.drop x‖^2 + (height x)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc,EuclideanSpace.real_norm_sq_eq]
  rfl

theorem rad_pos {s : ℝ} (hs : s ∈ Icc (-(7/8:ℝ)) (7/8)) : 0 < 1 - s^2 := by
  rcases hs with ⟨h,g⟩
  nlinarith

theorem lat_mem {t : ℝ} (ht : t ∈ I) : lat t ∈ Icc (-(7/8:ℝ)) (7/8) := by
  unfold lat
  constructor <;> linarith [ht.1,ht.2]

def embed (p : Space k) := join (lat p.1) (rad (lat p.1) • p.2)
def recover (x : Ambient k) : Space k :=
  ((height x + 7/8) * (4/7), (rad (height x))⁻¹ • Hemisphere.drop x)

theorem recover_embed (p : Space k) (h : 0 < 1 - lat p.1 ^ 2) : recover (embed p) = p := by
  simp only [recover,embed,height_join,drop_join]
  rw [inv_smul_smul₀ (show rad (lat p.1) ≠ 0 from (Real.sqrt_pos.mpr h).ne')]
  ext1
  · unfold lat; ring
  · rfl

theorem embed_smooth (p : Space k) (h : p.1 ∈ I) :
    ContDiffAt ℝ ⊤ embed p ∧ Function.Injective (fderiv ℝ embed p) := by
  have hp := rad_pos (lat_mem h)
  have ht : ContDiffAt ℝ ⊤ (fun z : Space k => lat z.1) p := by unfold lat; fun_prop
  have hr : ContDiffAt ℝ ⊤ (fun z : Space k => rad (lat z.1)) p :=
    (contDiffAt_const.sub (ht.pow 2)).sqrt hp.ne'
  have he : ContDiffAt ℝ ⊤ embed p := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [embed,join,PiLp.toLp_apply,Fin.lastCases_last] using ht
    · simp only [embed,join,PiLp.toLp_apply,Fin.lastCases_castSucc]
      exact (contDiffAt_piLp_apply 2).comp p (hr.smul contDiffAt_snd)
  have hq : 0 < 1 - height (embed p)^2 := by simpa [embed] using hp
  have hy : ContDiffAt ℝ ⊤ height (embed p) := contDiffAt_piLp_apply _
  have hs : ContDiffAt ℝ ⊤ (fun z : Ambient k => rad (height z)) (embed p) :=
    (contDiffAt_const.sub (hy.pow 2)).sqrt hq.ne'
  have hc : ContDiffAt ℝ ⊤ recover (embed p) :=
    ((hy.add contDiffAt_const).mul contDiffAt_const).prodMk
      ((hs.inv (Real.sqrt_pos.mpr hq).ne').smul (Hemisphere.drop_smooth _))
  have eq : recover ∘ embed =ᶠ[𝓝 p] id := by
    have hpos : ∀ᶠ z : Space k in 𝓝 p, 0 < 1 - lat z.1 ^ 2 :=
      (continuousAt_const.sub (ht.continuousAt.pow 2)).eventually (lt_mem_nhds hp)
    filter_upwards [hpos] with x hx using recover_embed x hx
  have ed := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (hc.differentiableAt (by simp)) (he.differentiableAt (by simp)),fderiv_id] at ed
  refine ⟨he,fun x y hx => ?_⟩
  exact (DFunLike.congr_fun ed x).symm.trans
    ((congrArg (fderiv ℝ recover (embed p)) hx).trans (DFunLike.congr_fun ed y))

theorem image_norm (p : Cylinder k) : ‖embed (coord p)‖ = 1 := by
  have he := norm_eq (embed (coord p))
  have h : ‖p.2.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.2.property
  have hr := rad_pos (lat_mem p.1.property)
  have he' : ‖embed (coord p)‖ ^ 2 = 1 := by
    rw [he]
    simp only [embed,coord,drop_join,height_join,norm_smul,h,mul_one,rad,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.le]
    ring
  nlinarith [norm_nonneg (embed (coord p))]

def toBand (p : Cylinder k) : (holes k).domain :=
  ⟨⟨embed (coord p),by rw [Metric.mem_sphere,dist_zero_right,image_norm]⟩,
    (domain_eq _).mpr (by simp only [embed,coord,height_join]; exact lat_mem p.1.property)⟩

theorem toBand_bijective : Function.Bijective (toBand (k := k)) := by
  constructor
  · intro x y h
    have he : embed (coord x) = embed (coord y) := congrArg (fun p => p.val.val) h
    have eq : coord x = coord y := by
      have eq := congrArg recover he
      rw [recover_embed _ (rad_pos (lat_mem x.1.property)),
        recover_embed _ (rad_pos (lat_mem y.1.property))] at eq
      exact eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · intro x
    let y := x.val.val
    let t := height y
    have ht : t ∈ Icc (-(7/8:ℝ)) (7/8) := (domain_eq x.val).mp x.property
    have hr : 0 < rad t := Real.sqrt_pos.mpr (rad_pos ht)
    have hn : ‖y‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.val.property
    have hd : ‖Hemisphere.drop y‖ = rad t := by
      have he : ‖y‖ ^ 2 = ‖Hemisphere.drop y‖ ^ 2 + t ^ 2 := norm_eq y
      have hs : (rad t)^2 = 1 - t^2 := Real.sq_sqrt (rad_pos ht).le
      nlinarith [norm_nonneg (Hemisphere.drop y)]
    let s : I := ⟨(t + 7/8) * (4/7),by constructor <;> linarith [ht.1,ht.2]⟩
    have hl : lat s.val = t := by dsimp [lat,s]; ring
    let z : ↥(Sphere (k+1)) := ⟨(rad t)⁻¹ • Hemisphere.drop y,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,hd,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']⟩
    refine ⟨(s,z),Subtype.ext (Subtype.ext ?_)⟩
    change join (lat s.val) (rad (lat s.val) • (rad t)⁻¹ • Hemisphere.drop y) = y
    rw [hl,smul_inv_smul₀ hr.ne']
    exact join_drop _

def homeo (k : ℕ) : Cylinder k ≃ₜ (holes k).domain :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ toBand_bijective) (by
    change Continuous (toBand (k := k))
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (embed_smooth (coord p) p.1.property).1.continuousAt.comp
      (show ContinuousAt coord p by unfold coord; fun_prop))

theorem end_image : homeo k '' {p | ends p} = (holes k).rim := by
  ext x
  obtain ⟨p,rfl⟩ := (homeo k).surjective x
  rw [(homeo k).injective.mem_set_image,rim_eq]
  change (p.1 = 0 ∨ p.1 = 1) ↔ height (embed (coord p)) = _ ∨ height (embed (coord p)) = _
  simp only [embed,height_join,coord,lat,Subtype.ext_iff,show (0 : I).val = 0 from rfl,show (1 : I).val = 1 from rfl]
  exact or_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)

theorem twoHoles (k : ℕ) (hk : 2 ≤ k) :
    Present k (fun x : (holes k).domain => x.val.val) (holes k).rim := by
  rw [← end_image]
  exact cylinderImage hk (homeo k) _ embed (fun _ => rfl)
    (fun x => embed_smooth _ x.1.property)
end Band


namespace Capped
open Band Position
open scoped RealInnerProductSpace
variable {k : ℕ}

def stretch (L : Ambient k ≃L[ℝ] Ambient k) (x : Ambient k) :=
  (‖x‖ / ‖L x‖) • L x

theorem stretch_norm (L : Ambient k ≃L[ℝ] Ambient k) (x : Ambient k) :
    ‖stretch L x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h,stretch]
  rw [stretch,norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((show L x ≠ 0 by simpa using L.injective.ne h)))]

theorem stretch_inv (L : Ambient k ≃L[ℝ] Ambient k) (x : Ambient k) :
    stretch L.symm (stretch L x) = x := by
  by_cases h : x = 0
  · simp [h,stretch]
  have hx := norm_pos_iff.mpr h
  have hy := norm_pos_iff.mpr ((show L x ≠ 0 by simpa using L.injective.ne h))
  have he : L.symm (stretch L x) = (‖x‖ / ‖L x‖) • x := by
    rw [stretch,map_smul,L.symm_apply_apply]
  rw [stretch,stretch_norm,he,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  field_simp
  simp

theorem stretch_smooth (L : Ambient k ≃L[ℝ] Ambient k) (x : Ambient k) (h : x ≠ 0) :
    ContDiffAt ℝ ⊤ (stretch L) x := by
  have hn := (show L x ≠ 0 by simpa using L.injective.ne h)
  unfold stretch
  exact ((contDiffAt_id.norm ℝ h).div (L.contDiff.contDiffAt.norm ℝ hn)
    (norm_ne_zero_iff.mpr hn)).smul L.contDiff.contDiffAt

theorem stretch_inj (L : Ambient k ≃L[ℝ] Ambient k) (x : Ambient k) (h : x ≠ 0) :
    Function.Injective (fderiv ℝ (stretch L) x) := by
  have hn : stretch L x ≠ 0 := norm_ne_zero_iff.mp (by rw [stretch_norm]; exact norm_ne_zero_iff.mpr h)
  have e := fderiv_comp x ((stretch_smooth L.symm _ hn).differentiableAt (by simp))
    ((stretch_smooth L _ h).differentiableAt (by simp))
  rw [show stretch L.symm ∘ stretch L = id from funext (stretch_inv L),fderiv_id] at e
  intro y z hy
  exact (DFunLike.congr_fun e y).trans ((congrArg (fderiv ℝ (stretch L.symm) (stretch L x)) hy).trans
    (DFunLike.congr_fun e z).symm)

theorem unit (x : World k) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

theorem nz (x : World k) : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)

def act (L : Ambient k ≃L[ℝ] Ambient k) (x : World k) : World k :=
  ⟨stretch L x.val,by rw [Metric.mem_sphere,dist_zero_right,stretch_norm,unit]⟩

theorem act_cont (L : Ambient k ≃L[ℝ] Ambient k) : Continuous (act L) :=
  (continuous_iff_continuousAt.mpr (fun x : World k =>
    ((stretch_smooth L x.val (nz x)).continuousAt.comp continuousAt_subtype_val))).subtype_mk _

def move (L : Ambient k ≃L[ℝ] Ambient k) : World k ≃ₜ World k where
  toFun := act L
  invFun := act L.symm
  left_inv x := Subtype.ext (stretch_inv L x.val)
  right_inv x := Subtype.ext (stretch_inv L.symm x.val)
  continuous_toFun := act_cont L
  continuous_invFun := act_cont L.symm

def slide (w : Ambient k) (h : height w = 0) : Ambient k ≃L[ℝ] Ambient k where
  toFun x := x + height x • w
  invFun x := x - height x • w
  map_add' x y := by simp [height,add_smul]; abel
  map_smul' a x := by simp [height,smul_add,smul_smul]
  left_inv x := by
    unfold height at *
    simp [h]
  right_inv x := by
    unfold height at *
    simp [h]
  continuous_toFun := by unfold height; fun_prop
  continuous_invFun := by unfold height; fun_prop

theorem move_band (P : Set (World k)) (hp : P.Finite) :
    ∃ L : Ambient k ≃L[ℝ] Ambient k, ∀ x ∈ P, |height (move L x).val| < 7/8 := by
  let r := fun x : World k => 3 / |height x.val|
  obtain ⟨R,hR⟩ := ((hp.image r).insert 1).bddAbove
  have hr : 1 ≤ R := hR (mem_insert _ _)
  let w : Ambient k := EuclideanSpace.single 0 R
  have hw : height w = 0 := by simp [height,w]
  have hnorm : ‖w‖ = R := by simp [w,Real.norm_of_nonneg (show 0 ≤ R by linarith)]
  let L := slide w hw
  refine ⟨L,fun x hx => ?_⟩
  have hn := norm_pos_iff.mpr ((show L x.val ≠ 0 by simpa using L.injective.ne (nz x)))
  have he : height (move L x).val = (1 / ‖L x.val‖) * height x.val := by
    change height (stretch L x.val) = _
    rw [stretch,unit]
    change (1 / ‖L x.val‖) * height (x.val + height x.val • w) = _
    unfold height at *
    simp [hw]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 1 / ‖L x.val‖)]
  by_cases ht : height x.val = 0
  · rw [ht]; norm_num
  have ht' := abs_pos.mpr ht
  have hbound : 3 / |height x.val| ≤ R := hR (mem_insert_of_mem _ (mem_image_of_mem r hx))
  have hl := (div_le_iff₀ ht').mp hbound
  have htri := norm_sub_le (L x.val) x.val
  rw [show L x.val - x.val = height x.val • w from add_sub_cancel_left _ _,norm_smul,
    Real.norm_eq_abs,hnorm,unit] at htri
  have ha : |height x.val| ≤ 1 := by
    have eq := Band.norm_eq x.val
    rw [unit] at eq
    nlinarith [sq_abs (height x.val),sq_nonneg ‖Hemisphere.drop x.val‖]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hn]
  nlinarith

def signH (b : Bool) (x : World k) := height (Hemisphere.flip b x).val
theorem sign_eq (b : Bool) (x : World k) : signH b x = if b then -height x.val else height x.val := by
  cases b <;> rfl

def polar (k : ℕ) (b : Bool) (r : ℝ) := {x : World k | r ≤ signH b x}
def polarOpen (k : ℕ) (b : Bool) (r : ℝ) := {x : World k | r < signH b x}

theorem cap_param (k : ℕ) (b : Bool) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ f : C(↥(Disk (k+1)),World k), IsEmbedding f ∧
      range (f ∘ interiorInclusion _) = polarOpen k b r ∧ range f = polar k b r := by
  let a : Hemisphere.Label (k+1) := (Fin.last _,b)
  let s := rad r
  have hr' : 0 < 1 - r^2 := by nlinarith [hr.1,hr.2]
  have hs : 0 < s := Real.sqrt_pos.mpr hr'
  have he : s^2 = 1 - r^2 := Real.sq_sqrt hr'.le
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg r]
  let d : ↥(Disk (k+1)) → ↥(Disk (k+1)) := fun x => ⟨s • x.val,by
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le hx).trans hs1⟩
  have hd : Continuous d := by unfold d; fun_prop
  let f : C(↥(Disk (k+1)),World k) := ⟨_,(Hemisphere.chart a).continuous.comp hd⟩
  have hsign (x : ↥(Disk (k+1))) :
      0 ≤ signH b (Hemisphere.chart a x) ∧
      (signH b (Hemisphere.chart a x))^2 = 1 - ‖x.val‖^2 := by
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    have h : signH b (Hemisphere.chart a x) = √(1 - ‖x.val‖^2) := by
      simp only [signH,a,Hemisphere.chart,ContinuousMap.coe_mk,Hemisphere.flip_flip]
      simp [height,P202.Homology.RealProjectiveHomology.hemisphere,
        P202Specs.RealProjectiveHomology.hemisphereVector]
    rw [h]
    exact ⟨Real.sqrt_nonneg _,Real.sq_sqrt (by nlinarith [norm_nonneg x.val])⟩
  have hpre (y : World k) (hy : r ≤ signH b y) :
      ∃ x, f x = y ∧ (r < signH b y → ‖x.val‖ < 1) := by
    have hm : y ∈ Hemisphere.body a :=
      ⟨fun j hj => ((Fin.le_last j).not_gt hj).elim,hr.1.le.trans hy⟩
    rw [← Hemisphere.chart_body] at hm
    obtain ⟨v,rfl⟩ := hm
    have hh := (hsign v).2
    have hle : ‖v.val‖ ≤ s := by nlinarith [hr.1]
    have hnorm : ‖s⁻¹ • v.val‖ = s⁻¹ * ‖v.val‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    let x : ↥(Disk (k+1)) := ⟨s⁻¹ • v.val,by
      rw [Metric.mem_closedBall,dist_zero_right,hnorm,inv_mul_le_iff₀ hs,mul_one]; exact hle⟩
    refine ⟨x,congrArg (Hemisphere.chart a)
      (show d x = v from Subtype.ext (smul_inv_smul₀ hs.ne' v.val)),fun h => ?_⟩
    change ‖s⁻¹ • v.val‖ < 1
    rw [hnorm,inv_mul_lt_iff₀ hs,mul_one]
    nlinarith [hr.1]
  have hpost (x) : r ≤ signH b (f x) ∧ (‖x.val‖ < 1 → r < signH b (f x)) := by
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    obtain ⟨h,h'⟩ := hsign (d x)
    have hnorm : ‖(d x).val‖ = s * ‖x.val‖ := by
      change ‖s • x.val‖ = _
      rw [norm_smul,Real.norm_of_nonneg hs.le]
    change r ≤ signH b (Hemisphere.chart a (d x)) ∧
      (‖x.val‖ < 1 → r < signH b (Hemisphere.chart a (d x)))
    have hn := norm_nonneg (d x).val
    have hle : ‖(d x).val‖ ≤ s := hnorm.trans_le (mul_le_of_le_one_right hs.le hx)
    constructor
    · nlinarith
    · intro ht
      have hl : ‖(d x).val‖ < s := hnorm.trans_lt (mul_lt_of_lt_one_right hs ht)
      nlinarith
  refine ⟨f,(f.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_⟩
  · intro x y h
    have hd' : d x = d y := (Hemisphere.chart_embedding a).injective h
    exact Subtype.ext (smul_right_injective _ hs.ne' (congrArg Subtype.val hd'))
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (hpost _).2 (by simpa only [interiorInclusion,Metric.mem_ball,dist_zero_right] using x.property)
    · intro hy
      obtain ⟨x,hx,h⟩ := hpre y (le_of_lt hy)
      exact ⟨⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using h hy⟩,hx⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩; exact (hpost x).1
    · intro hy
      obtain ⟨x,hx,_⟩ := hpre y hy
      exact ⟨x,hx⟩

end Capped
namespace Capped
open Band Position Prism
variable {k : ℕ} {T : Grid}
def edgeVal (b : Bool) : ℝ := if b then 0 else 1
def onEnd (b : Bool) : Slot T → Prop
  | .inl i => i.val = edgeVal b
  | .inr _ => False

theorem onEnd_side {s : Slot T} (b : Bool) (h : onEnd b s) : side s := by
  cases s <;> cases b <;> simp_all [side,onEnd,edgeVal]

theorem side_iff {s : Slot T} : side s ↔ ∃ b, onEnd b s := by
  cases s <;> simp [side,onEnd,edgeVal,Bool.exists_bool,or_comm]

theorem onEnd_unique {s : Slot T} {b c : Bool} (hb : onEnd b s) (hc : onEnd c s) : b = c := by
  cases s <;> cases b <;> cases c <;> simp_all [onEnd,edgeVal]

theorem oneEdge {i : ↥T.cuts} {b : Bool} (h : i.val = edgeVal b) :
    ∃ e : T.Edge, ∀ f : T.Edge, i.val ∈ Icc f.lo f.hi ↔ f = e := by
  cases b
  · have he : i.val = 1 := h
    obtain ⟨e,he'⟩ := Grid.leftEdge T.one zero_lt_one
    refine ⟨e,fun f => ?_⟩
    rw [he]
    constructor
    · intro h
      have hf := h.2.antisymm (T.bounds _ f.right).2
      exact Grid.Edge.eq_of_cross (by rw [he',hf]; exact f.lt) (by rw [← hf,← he']; exact e.lt)
    · rintro rfl; rw [← he']; exact ⟨f.lt.le,le_rfl⟩
  · have he : i.val = 0 := h
    obtain ⟨e,he'⟩ := Grid.rightEdge T.zero zero_lt_one
    refine ⟨e,fun f => ?_⟩
    rw [he]
    constructor
    · intro h
      have hf := h.1.antisymm (T.bounds _ f.left).1
      exact Grid.Edge.eq_of_cross (by rw [hf,← he']; exact e.lt) (by rw [he',← hf]; exact f.lt)
    · rintro rfl; rw [← he']; exact ⟨le_rfl,f.lt.le⟩

def belt (x : Cylinder k) : World k := (Band.homeo k x).val
theorem belt_inj : Function.Injective (belt (k := k)) :=
  Subtype.val_injective.comp (Band.homeo k).injective
theorem belt_height (x : Cylinder k) : height (belt x).val = lat x.1.val := by
  change height (embed (coord x)) = _
  rw [embed,height_join]; rfl

theorem belt_mem (p : Cylinder k) (b : Bool) :
    belt p ∈ polar k b (7/8) ↔ p.1.val = edgeVal b := by
  change 7/8 ≤ signH b (belt p) ↔ _
  rw [sign_eq,belt_height]
  cases b <;> simp only [lat,edgeVal,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> intro h <;> linarith [p.1.property.1,p.1.property.2]

theorem belt_out (p : Cylinder k) (b : Bool) :
    belt p ∉ polarOpen k b (7/8) := by
  change ¬ (7/8 < signH b (belt p))
  rw [sign_eq,belt_height]
  have h := lat_mem p.1.property
  split <;> linarith [h.1,h.2]

theorem sameCap {x : World k} {b c : Bool}
    (h : x ∈ polarOpen k b (7/8)) (h' : x ∈ polar k c (7/8)) : b = c := by
  change 7/8 < signH b x at h
  change 7/8 ≤ signH c x at h'
  rw [sign_eq] at h h'
  cases b <;> cases c <;> simp_all <;> linarith

def full (T : Grid) (F : Cylinder k ≃ₜ Cylinder k) :
    Pattern (Tile k T ⊕ Bool) (World k) where
  dim := Sum.elim (pattern T F).dim (fun _ => k+1)
  core := Sum.elim (fun a => belt '' (pattern T F).core a) (fun b => polarOpen k b (7/8))
  body := Sum.elim (fun a => belt '' (pattern T F).body a) (fun b => polar k b (7/8))
  rim := fun _ => False
  face
    | .inl a,.inl b => (pattern T F).face a b
    | .inl a,.inr b => onEnd b a.1
    | .inr _,.inl _ => False
    | .inr a,.inr b => a = b

variable (F : Cylinder k ≃ₜ Cylinder k)

theorem endTop (d : Tile k T) (hd : (pattern T F).dim d = k) (b : Bool) (h : onEnd b d.1) :
    ∃ a, (pattern T F).dim a = k+1 ∧
      ∀ c, (pattern T F).dim c = k+1 → ((pattern T F).face d c ↔ c = a) := by
  obtain ⟨s,i,u⟩ := d
  cases s with
  | inr e => exact False.elim h
  | inl j =>
    change i.val + 0 = k at hd
    have hi : i = Fin.last k := Fin.ext (by simp; omega)
    subst i
    obtain ⟨e,he⟩ := oneEdge (i := j) (b := b) h
    refine ⟨tile k e u,rfl,?_⟩
    intro c hc
    obtain ⟨f,v,rfl⟩ := top_cases F c hc
    simp only [pattern,tile,sub,Hemisphere.Below,he f]
    simp [eq_comm]

variable {Q : Set (Cylinder k)} (H : (pattern T F).Rules k {p | ends p} Q)
include H

theorem twoFull (d : Tile k T ⊕ Bool) (hd : (full T F).dim d = k) :
    ∃ a b, (full T F).dim a = k+1 ∧ (full T F).dim b = k+1 ∧ a ≠ b ∧
      ∀ c, (full T F).dim c = k+1 → ((full T F).face d c ↔ c = a ∨ c = b) := by
  cases d with
  | inr b => change k+1 = k at hd; omega
  | inl d =>
    change (pattern T F).dim d = k at hd
    by_cases hs : side d.1
    · obtain ⟨b,hb⟩ := side_iff.mp hs
      obtain ⟨a,ha,he⟩ := endTop F d hd b hb
      refine ⟨.inl a,.inr b,ha,rfl,by simp,?_⟩
      rintro (c|c) hc
      · simp only [Sum.inl.injEq,reduceCtorEq,or_false]; exact he c hc
      · simp only [reduceCtorEq,false_or,Sum.inr.injEq]
        exact ⟨fun h => onEnd_unique h hb,fun e => e.symm ▸ hb⟩
    · obtain ⟨a,b,ha,hb,hne,he⟩ := H.two d hd hs
      refine ⟨.inl a,.inl b,ha,hb,by simpa,?_⟩
      rintro (c|c) hc
      · simp only [Sum.inl.injEq]; exact he c hc
      · exact iff_of_false (fun h => hs (onEnd_side c h)) (by simp)

def old (a : (pattern T F).Level (k+1)) : (full T F).Level (k+1) := ⟨.inl a.val,a.property⟩

theorem dualFull (a b : (full T F).Level (k+1)) :
    Relation.ReflTransGen ((full T F).Neighbors k) a b := by
  have step (c : (full T F).Level (k+1)) : ∃ d,
      Relation.ReflTransGen ((full T F).Neighbors k) c (old F d) ∧
      Relation.ReflTransGen ((full T F).Neighbors k) (old F d) c := by
    obtain ⟨c,hc⟩ := c
    cases c with
    | inl d => exact ⟨⟨d,hc⟩,.refl,.refl⟩
    | inr u =>
      let j : ↥T.cuts := ⟨edgeVal u, by cases u; exact T.one; exact T.zero⟩
      let l : Tile k T := (.inl j,Fin.last k,false)
      have hl : onEnd u l.1 := rfl
      obtain ⟨t,ht,he⟩ := endTop F l rfl u hl
      have hf := (he t ht).mpr rfl
      exact ⟨⟨t,ht⟩,.single ⟨.inl l,rfl,id,hl,hf⟩,.single ⟨.inl l,rfl,id,hf,hl⟩⟩
  obtain ⟨x,hx,_⟩ := step a
  obtain ⟨y,_,hy⟩ := step b
  refine hx.trans (Relation.ReflTransGen.trans ?_ hy)
  refine Relation.ReflTransGen.lift (r := (pattern T F).Neighbors k)
    (p := (full T F).Neighbors k) (old F) ?_ x y (H.dual x y)
  rintro i j ⟨d,hd,_,hi,hj⟩
  exact ⟨.inl d,hd,id,hi,hj⟩

theorem full_rules (hf : ∀ x, ends x → (F x).1 = x.1) :
    (full T F).Rules k ∅ (belt '' Q) := by
  refine ⟨?_,?_,?_,?_,?_,fun _ _ _ => Iff.rfl, fun _ _ => id,?_,?_,
    fun d hd _ => twoFull F H d hd,dualFull F H,?_⟩
  · intro x
    by_cases h : x ∈ (holes k).domain
    · obtain ⟨p,hp⟩ := (Band.homeo k).surjective ⟨x,h⟩
      obtain ⟨a,ha⟩ := H.cover p
      exact ⟨.inl a,p,ha,congrArg Subtype.val hp⟩
    rw [domain_eq,mem_Icc,not_and_or] at h
    rcases h with h|h
    · refine ⟨.inr true,show 7/8 < signH true x from ?_⟩
      rw [sign_eq,ite_eq_left rfl]; linarith
    · exact ⟨.inr false,lt_of_not_ge h⟩
  · rintro (a|a) (b|b) x hx hy
    · obtain ⟨p,hp,rfl⟩ := hx
      exact congrArg Sum.inl (H.unique _ _ _ hp (belt_inj.mem_set_image.mp hy))
    · obtain ⟨p,_,rfl⟩ := hx
      exact (belt_out p b hy).elim
    · obtain ⟨p,_,rfl⟩ := hy
      exact (belt_out p a hx).elim
    · exact congrArg Sum.inr (sameCap (b := a) (c := b) hx ((show (7:ℝ)/8 < signH b x from hy).le))
  · rintro (a|a) (b|b) x hx hy
    · obtain ⟨p,hp,rfl⟩ := hx
      exact H.meet _ _ _ hp (belt_inj.mem_set_image.mp hy)
    · obtain ⟨p,hp,rfl⟩ := hx
      have h := (belt_mem p b).mp hy
      have hend : ends p := by
        cases b
        · exact Or.inr (Subtype.ext h)
        · exact Or.inl (Subtype.ext h)
      have hs : side a.1 := (H.bd a p hp).mp hend
      have hi : (F p).1.val ∈ inside a.1 := hp.1
      rw [hf p hend,h] at hi
      change onEnd b a.1
      generalize a.1 = s at hs hi ⊢
      cases s with
      | inl i => exact (show edgeVal b = i.val from hi).symm
      | inr _ => exact False.elim hs
    · obtain ⟨p,_,rfl⟩ := hy
      exact belt_out p a hx
    · exact sameCap hx hy
  · rintro (a|a) (b|b) h
    · exact image_mono (H.nested _ _ h)
    · rintro _ ⟨p,hp,rfl⟩
      have hi : (F p).1.val ∈ whole a.1 := hp.1
      change onEnd b a.1 at h
      have hh : (F p).1.val = edgeVal b := by
        generalize a.1 = s at h hi
        cases s with
        | inl i => exact (show (F p).1.val = i.val from hi).trans h
        | inr _ => exact False.elim h
      have hs := onEnd_side b h
      have hend : ends (F p) := by
        cases b
        · exact Or.inr (Subtype.ext hh)
        · exact Or.inl (Subtype.ext hh)
      have he : ends p := by
        obtain ⟨d,hd⟩ := H.cover p
        apply (H.bd _ _ hd).mpr
        apply (slot_side hd.1).mp
        exact hend.imp (fun h => congrArg Subtype.val h) (fun h => congrArg Subtype.val h)
      rw [hf p he] at hh
      exact (belt_mem p b).mpr hh
    · exact False.elim h
    · change a = b at h; subst b; exact Subset.rfl
  · rintro (a|a) (b|b) h
    · exact (H.lower _ _ h).imp (congrArg Sum.inl) id
    · right
      exact lt_of_le_of_ne (H.dim a) (fun he => H.top _ he (onEnd_side b h))
    · exact False.elim h
    · exact Or.inl (congrArg Sum.inr h)
  · rintro (a|a)
    · exact H.dim a
    · exact le_rfl
  · rintro (a|a)
    · obtain ⟨b,hb,h⟩ := H.pure a
      exact ⟨.inl b,hb,h⟩
    · exact ⟨.inr a,rfl,rfl⟩
  · rintro x ⟨p,hp,rfl⟩
    obtain ⟨a,ha,h⟩ := H.marks _ hp
    exact ⟨.inl a,ha,p,h,rfl⟩
omit H

theorem full_fits (M : ∀ a, Fits coord Q ((pattern T F).core a)
    ((pattern T F).body a) ((pattern T F).dim a))
    (a : Tile k T ⊕ Bool) : Fits Subtype.val (belt '' Q)
      ((full T F).core a) ((full T F).body a) ((full T F).dim a) := by
  cases a with
  | inr b =>
    obtain ⟨f,he,hu,hv⟩ := cap_param k b (r := 7/8) (by constructor <;> norm_num)
    refine ⟨f,he,hu,hv,?_⟩
    rintro _ ⟨p,_,rfl⟩ h
    exact (belt_out p b h).elim
  | inl a =>
    let e := Band.homeo k
    have h := (M a).transfer e (v := fun p => p.val.val) embed (fun _ => rfl)
      (fun x _ => embed_smooth _ x.1.property)
    obtain ⟨f,he,hu,hv,hm⟩ := h
    refine ⟨⟨Subtype.val ∘ f,continuous_subtype_val.comp f.continuous⟩,
      IsEmbedding.subtypeVal.comp he,?_,?_,?_⟩
    · exact (range_comp Subtype.val (f ∘ interiorInclusion _)).trans
        (by rw [hu,image_image]; rfl)
    · exact (range_comp Subtype.val f).trans (by rw [hv,image_image]; rfl)
    · rintro _ ⟨p,hp,rfl⟩ h
      have ha := belt_inj.mem_set_image.mp h
      obtain ⟨h₁,h₂⟩ := hm (e p) (mem_image_of_mem e hp) (mem_image_of_mem e ha)
      exact ⟨congrArg Subtype.val h₁,h₂⟩

def model (T : Grid) (F : Cylinder k ≃ₜ Cylinder k) (L : Ambient k ≃L[ℝ] Ambient k) :=
  (full T F).transport (move L)

theorem sphereData (hk : 2 ≤ k) (P : Set (World k)) (hp : P.Finite) :
    ∃ (T : Grid) (F : Cylinder k ≃ₜ Cylinder k) (L : Ambient k ≃L[ℝ] Ambient k),
      let D := model T F L
      D.Rules k ∅ P ∧
      (∀ a, Fits Subtype.val P (D.core a) (D.body a) (D.dim a)) ∧
      ∀ p ∈ P, ∃ (e : T.Edge) (b : Bool), p ∈ D.core (.inl (tile k e b)) := by
  obtain ⟨R,hR⟩ := move_band P hp
  let Q := belt ⁻¹' (move R '' P)
  have hq : Q.Finite := (hp.image (move R)).preimage belt_inj.injOn
  have bound (x : Cylinder k) (hx : x ∈ Q) : |lat x.1.val| < 7/8 := by
    rw [← belt_height]
    obtain ⟨p,hp,he⟩ := hx
    rw [← he]; exact hR p hp
  have hd : Disjoint Q {p | ends p} := by
    refine disjoint_left.mpr fun x hx h => ?_
    have hh := abs_lt.mp (bound x hx)
    rcases h with h|h <;> norm_num [lat,h] at hh
  have he : belt '' Q = move R '' P := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp (hR p hp)
    have hm := (domain_eq (move R p)).mpr ⟨hl.le,hu.le⟩
    obtain ⟨x,hx⟩ := (Band.homeo k).surjective ⟨move R p,hm⟩
    have hy : belt x = move R p := congrArg Subtype.val hx
    exact ⟨x,⟨p,hp,hy.symm⟩,hy⟩
  obtain ⟨F,G,T,m,hF,hfix,hG,hD,hm⟩ := separatedGrid Q hq hd
  have H := Prism.rules F (by omega) hF Q m hm
  have fit (a : Tile k T) :
      Fits coord Q ((pattern T F).core a) ((pattern T F).body a) ((pattern T F).dim a) := by
    by_cases h : (Q ∩ (pattern T F).core a).Nonempty
    · obtain ⟨p,hP,hc⟩ := h
      obtain ⟨b,rfl⟩ := marked_tile F Q m hm a ⟨p,hP⟩ hc
      exact fit_marked F Q _ b p ⟨hP,hc⟩ (one_mark F Q m hm _) G hG hD
    exact fit_empty F Q a h
  have hP : move R.symm '' (belt '' Q) = P := by
    rw [he,image_image]
    change ((move R).symm ∘ move R) '' P = _
    simp
  refine ⟨T,F,R.symm,?_,?_,?_⟩
  · have h := (full_rules F H hfix).transport (move R.symm)
    rw [image_empty,hP] at h
    exact h
  · intro a
    have h := (full_fits F fit a).transfer (move R.symm) (v := Subtype.val)
      (stretch R.symm) (fun _ => rfl)
      (fun x _ => ⟨stretch_smooth _ _ (nz x),stretch_inj _ _ (nz x)⟩)
    rw [hP] at h
    exact h
  · intro p h
    rw [← hP] at h
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := h
    obtain ⟨a,ha,hu⟩ := H.marks x hx
    obtain ⟨e,b,rfl⟩ := top_cases F a ha
    exact ⟨e,b,_,⟨x,hu,rfl⟩,rfl⟩

theorem wholeSphere (hk : 2 ≤ k) : Present k (fun p : World k => p.val) ∅ := by
  intro P hp _
  let : SimplyConnectedSpace (World k) := (P202.Topology.spheresSimplyConnected (k+1) (by omega)).2
  obtain ⟨T,F,L,H,M,_⟩ := sphereData hk P hp
  exact (model T F L).assemble H M isClosed_empty

def none (k : ℕ) : Holes k 0 where
  pole := Fin.elim0
  radius := Fin.elim0
  small := fun i => Fin.elim0 i
  apart := fun i => Fin.elim0 i

theorem zeroHoles (hk : 2 ≤ k) :
    Present k (fun x : (none k).domain => x.val.val) (none k).rim := by
  let e : (none k).domain ≃ₜ World k :=
    (Homeomorph.setCongr (show (none k).domain = univ by ext; simp [Holes.domain])).trans
      (Homeomorph.Set.univ _)
  let : SimplyConnectedSpace (World k) := (P202.Topology.spheresSimplyConnected (k+1) (by omega)).2
  let : SimplyConnectedSpace (none k).domain := e.toHomotopyEquiv.simplyConnectedSpace
  intro P hp _
  obtain ⟨T,F,L,H,M,_⟩ := sphereData hk (e '' P) (hp.image e)
  have hm (a) := (M a).transfer e.symm (v := fun x => x.val.val) id (fun _ => rfl)
    (fun x _ => ⟨contDiffAt_id, by rw [fderiv_id]; exact Function.injective_id⟩)
  have h := (Pattern.transport (model T F L) e.symm).assemble
    (H.transport e.symm) hm (by rw [image_empty]; exact isClosed_empty)
  have he : e.symm '' (e '' P) = P := by rw [image_image]; simp
  have hr : (none k).rim = ∅ := by ext; simp [Holes.rim]
  rw [he,image_empty] at h
  rw [hr]
  exact h
end Capped

namespace Pattern
section Carve
variable {L X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {P : Set X} {u : X → E}
  (D : Pattern L X) (U : Set X) (R : Set L)

variable (H : D.Rules k ∅ P) (M : ∀ a, Fits u P (D.core a) (D.body a) (D.dim a))
  (ht : ∀ d ∈ R, D.dim d = k+1)
  (hu : ∀ x, x ∈ U ↔ ∀ d ∈ R, x ∉ D.core d)

omit [TopologicalSpace X] in
include H ht hu in
theorem keep_body (a : ↥Rᶜ) : D.body a.val ⊆ U := by
  intro x hx
  apply (hu x).mpr
  intro d hd h
  rcases H.lower _ _ (H.meet d a.val _ h hx) with e|e
  · exact a.property (e ▸ hd)
  · rw [ht d hd] at e
    exact e.not_ge (H.dim a.val)

include H M ht hu in
theorem carve_fits (a : ↥Rᶜ) :
    Fits (fun x : U => u x.val) (Subtype.val ⁻¹' P) ((D.carve U R).core a)
      ((D.carve U R).body a) ((D.carve U R).dim a) := by
  obtain ⟨f,he,ho,hc,hm⟩ := M a.val
  have h (z) : f z ∈ U := D.keep_body U R H ht hu a (by rw [← hc]; exact mem_range_self z)
  let g : C(↥(Disk (D.dim a.val)),U) := ⟨fun z => ⟨_,h z⟩,f.continuous.subtype_mk _⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · exact IsEmbedding.of_comp g.continuous continuous_subtype_val he
  · ext x
    change _ ↔ x.val ∈ D.core a.val
    rw [← ho]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,congrArg Subtype.val hz⟩,
      fun ⟨z,hz⟩ => ⟨z,Subtype.ext hz⟩⟩
  · ext x
    change _ ↔ x.val ∈ D.body a.val
    rw [← hc]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,congrArg Subtype.val hz⟩,
      fun ⟨z,hz⟩ => ⟨z,Subtype.ext hz⟩⟩
  · intro x hx hx'
    obtain ⟨h₁,h₂⟩ := hm x.val hx hx'
    exact ⟨Subtype.ext h₁,h₂⟩

include H M ht hu in
theorem carve_connected [Finite L] [T2Space X] [SimplyConnectedSpace X] (hk : 2 ≤ k) :
    SimplyConnectedSpace U := by
  let C := D.cw H M
  let : Finite (Σ n, Cell X n) := D.finiteLabels
  let S : Set (Cell X (k+1)) := {a | a.val ∈ R}
  have e : U = (⋃ c ∈ S, openCell X (k+1) c)ᶜ := by
    ext x
    rw [hu]
    constructor
    · intro h hm
      obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hm
      exact h c.val hc ((D.levelFits M (k+1) c).choose_spec.2.1 ▸ hx)
    · intro h d hd hx
      apply h
      let c : Cell X (k+1) := ⟨d,ht d hd⟩
      have eq : openCell X (k+1) c = D.core d := (D.levelFits M _ c).choose_spec.2.1
      exact mem_iUnion₂.mpr ⟨c,hd,eq.symm ▸ hx⟩
  rw [e]
  apply deleteTopCells _ (by omega) _ S
  rintro n ⟨a⟩
  exact a.property ▸ H.dim a.val

include H M ht hu in
theorem carve_rules (B : Set U) (hb : ∀ x : U, x ∈ B ↔ ∃ d ∈ R, x.val ∈ D.body d)
    (hp : ∀ a ∉ R, ∃ c ∉ R, D.dim c = k+1 ∧ D.face a c)
    (hc : ∀ a b, Relation.ReflTransGen ((D.carve U R).Neighbors k) a b) :
    (D.carve U R).Rules k B (Subtype.val ⁻¹' P) := by
  have keep {x : U} {a : L} (h : x.val ∈ D.core a) : a ∉ R :=
    fun ha => (hu x.val).mp x.property a ha h
  refine ⟨?_,fun a b x ha hb => Subtype.ext (H.unique _ _ x.val ha hb),
    fun a b x ha hb => H.meet _ _ x.val ha hb,
    fun a b h => preimage_mono (H.nested _ _ h),?_,?_,?_,fun a => H.dim a.val,?_,?_,hc,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := H.cover x.val
    exact ⟨⟨a,keep ha⟩,ha⟩
  · intro a b h
    exact (H.lower _ _ h).imp Subtype.ext id
  · intro a x hx
    rw [hb]
    constructor
    · rintro ⟨d,hd,h⟩
      exact ⟨d,hd,H.meet _ _ x.val hx h⟩
    · rintro ⟨d,hd,h⟩
      obtain ⟨f,_,ho,hc,_⟩ := M a.val
      refine ⟨d,hd,H.nested _ _ h ?_⟩
      change x.val ∈ D.core a.val at hx
      rw [← ho] at hx
      rw [← hc]
      exact range_comp_subset_range _ _ hx
  · rintro a ha ⟨d,hd,h⟩
    rcases H.lower a.val d h with e|e
    · exact a.property (e.symm ▸ hd)
    · exact e.ne (ha.trans (ht d hd).symm)
  · intro a
    obtain ⟨c,hc,h₁,h₂⟩ := hp a.val a.property
    exact ⟨⟨c,hc⟩,h₁,h₂⟩
  · intro d hd hn
    have hnr : ¬ D.rim d.val := by
      obtain ⟨f,_,ho,_⟩ := M d.val
      let z : ↥(OpenDisk (D.dim d.val)) := ⟨0,Metric.mem_ball_self one_pos⟩
      have hz : (f ∘ interiorInclusion _) z ∈ D.core d.val := ho ▸ mem_range_self z
      exact fun h => (H.bd _ _ hz).mpr h
    obtain ⟨a,b,ha,hb,he,h⟩ := H.two d.val hd hnr
    have h₁ : a ∉ R := fun h' => hn ⟨a,h',(h a ha).mpr (.inl rfl)⟩
    have h₂ : b ∉ R := fun h' => hn ⟨b,h',(h b hb).mpr (.inr rfl)⟩
    refine ⟨⟨a,h₁⟩,⟨b,h₂⟩,ha,hb,fun e => he (congrArg Subtype.val e),fun c h' => ?_⟩
    refine (h c.val h').trans ?_
    apply or_congr <;> exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  · intro x hx
    obtain ⟨a,ha,h⟩ := H.marks x.val hx
    exact ⟨⟨a,keep h⟩,ha,h⟩
end Carve
end Pattern

namespace Pattern
variable {L X N Y : Type} {D : Pattern L X} {E : Pattern N Y} {k : ℕ} {c : L}

/-- The link conditions depend only on the dimensions and the face order
on the interval of faces below the chosen top cell. -/
theorem LinkRules.map (h : D.LinkRules k c) (hc : D.face c c)
    (i : {a // D.face a c} ↪ N)
    (dim : ∀ a, E.dim (i a) = D.dim a.val)
    (order : ∀ a b, E.face (i a) (i b) ↔ D.face a.val b.val)
    (onto : ∀ y, E.face y (i ⟨c,hc⟩) → y ∈ range i) :
    E.LinkRules k (i ⟨c,hc⟩) := by
  let f : D.Facet k c → E.Facet k (i ⟨c,hc⟩) := fun a =>
    ⟨i ⟨a.val,a.property.2⟩, (dim _).trans a.property.1, (order _ _).mpr a.property.2⟩
  have fi : Function.Injective f := by
    intro a b hab
    have h' := i.injective (congrArg Subtype.val hab)
    have hv := congrArg Subtype.val h'
    exact Subtype.ext hv
  have fs : Function.Surjective f := by
    rintro ⟨y,hy,fy⟩
    obtain ⟨a,rfl⟩ := onto y fy
    exact ⟨⟨a.val,(dim a).symm.trans hy,a.property⟩,rfl⟩
  have back (d : E.ProperFace (i ⟨c,hc⟩)) :
      ∃ a : D.ProperFace c, d.val = i ⟨a.val,a.property.2⟩ := by
    obtain ⟨a,ha⟩ := onto _ d.property.2
    refine ⟨⟨a.val,?_,a.property⟩,ha.symm⟩
    exact fun e => d.property.1 (ha.symm.trans (congrArg i (Subtype.ext e)))
  constructor
  · intro d
    obtain ⟨a,ha⟩ := back d
    obtain ⟨b,hb⟩ := h.pure a
    refine ⟨f b,?_⟩
    rw [ha]
    exact (order _ ⟨b.val,b.property.2⟩).mpr hb
  · intro d hd
    obtain ⟨a,ha⟩ := back d
    rw [ha,dim] at hd
    obtain ⟨b,g,hbg,two⟩ := h.two a hd
    refine ⟨f b,f g,fi.ne hbg,?_⟩
    intro z
    obtain ⟨w,rfl⟩ := fs z
    rw [ha, fi.eq_iff, fi.eq_iff]
    exact (order _ ⟨w.val,w.property.2⟩).trans (two w)
  · intro a b
    obtain ⟨x,rfl⟩ := fs a
    obtain ⟨y,rfl⟩ := fs b
    refine Relation.ReflTransGen.lift (r := D.Across k c) (p := E.Across k _) f ?_ x y (h.dual x y)
    rintro m n ⟨d,hd,dc,dm,dn⟩
    exact ⟨i ⟨d,dc⟩,(dim _).trans hd,(order _ _).mpr dc,
      (order _ ⟨m.val,m.property.2⟩).mpr dm,(order _ ⟨n.val,n.property.2⟩).mpr dn⟩

end Pattern

namespace Prism
open Hemisphere
variable {k : ℕ} {T : Grid} (F : Cylinder k ≃ₜ Cylinder k)
    (hk : 3 ≤ k) (e : T.Edge) (b : Bool)

/-- The end of a prism at a cut of the interval. -/
def endFacet (j : ↥T.cuts) (hj : j.val ∈ Icc e.lo e.hi) :
    (pattern T F).Facet k (tile k e b) :=
  ⟨(.inl j,Fin.last k,b),rfl,hj,.inl rfl⟩

def prev (k : ℕ) : Fin (k+1) := ⟨k-1,Nat.lt_succ_of_le (Nat.sub_le k 1)⟩

include hk in
theorem prev_lt : prev k < Fin.last k := by
  rw [Fin.lt_def,Fin.val_last]; dsimp [prev]; omega

/-- Each side is a prism over one of the two equatorial hemispheres. -/
def sideFacet (s : Bool) : (pattern T F).Facet k (tile k e b) :=
  ⟨(.inr e,prev k,s),Nat.sub_add_cancel (show 1 ≤ k by omega),rfl,.inr (prev_lt hk)⟩

include hk in
theorem facet_cases (a : (pattern T F).Facet k (tile k e b)) :
    (∃ j hj, a = endFacet F e b j hj) ∨ ∃ s, a = sideFacet F hk e b s := by
  obtain ⟨⟨u,i,t⟩,hd,hu,hi⟩ := a
  cases u with
  | inl j =>
    change i.val + 0 = k at hd
    change (i,t) = (Fin.last k,b) ∨ i < Fin.last k at hi
    have he : (i,t) = (Fin.last k,b) :=
      hi.resolve_right (by rw [Fin.lt_def,Fin.val_last]; omega)
    exact .inl ⟨j,hu,Subtype.ext (Prod.ext rfl he)⟩
  | inr v =>
    change i.val + 1 = k at hd
    change v = e at hu
    subst v
    have he : i = prev k := Fin.ext (by dsimp [prev]; omega)
    subst i
    exact .inr ⟨t,rfl⟩

include hk in
theorem link_pure (d : (pattern T F).ProperFace (tile k e b)) :
    ∃ a : (pattern T F).Facet k (tile k e b), (pattern T F).face d.val a.val := by
  obtain ⟨⟨u,i,t⟩,hne,hu,hi⟩ := d
  cases u with
  | inl j => exact ⟨endFacet F e b j hu,rfl,hi⟩
  | inr v =>
    change v = e at hu
    subst v
    change (i,t) = (Fin.last k,b) ∨ i < Fin.last k at hi
    have hl := hi.resolve_left (fun h => hne (Prod.ext rfl h))
    refine ⟨sideFacet F hk e b t,rfl,?_⟩
    have h : i ≤ prev k := by
      rw [Fin.lt_def,Fin.val_last] at hl
      rw [Fin.le_def]
      dsimp [prev]; omega
    exact h.lt_or_eq.elim Or.inr fun he => .inl (Prod.ext he rfl)

include hk in
theorem link_two (d : (pattern T F).ProperFace (tile k e b))
    (hd : (pattern T F).dim d.val = k-1) :
    ∃ a a' : (pattern T F).Facet k (tile k e b), a ≠ a' ∧
      ∀ z : (pattern T F).Facet k (tile k e b),
        (pattern T F).face d.val z.val ↔ z = a ∨ z = a' := by
  obtain ⟨⟨u,i,t⟩,_,hu,_⟩ := d
  cases u with
  | inl j =>
    change i.val + 0 = k-1 at hd
    have he : i = prev k := Fin.ext (by dsimp [prev]; omega)
    subst i
    refine ⟨endFacet F e b j hu,sideFacet F hk e b t,by simp [endFacet,sideFacet],?_⟩
    intro z
    constructor
    · intro h
      rcases facet_cases F hk e b z with ⟨l,hl,rfl⟩ | ⟨s,rfl⟩
      · have eq : j = l := h.1
        subst l
        exact .inl rfl
      · have eq : (prev k,t) = (prev k,s) :=
          h.2.resolve_right (lt_irrefl (prev k))
        exact .inr (Subtype.ext (Prod.ext rfl eq.symm))
    · rintro (rfl|rfl)
      · exact ⟨rfl,.inr (prev_lt hk)⟩
      · exact ⟨hu,.inl rfl⟩
  | inr v =>
    change v = e at hu
    subst v
    change i.val + 1 = k-1 at hd
    have hl : i < prev k := by rw [Fin.lt_def]; dsimp [prev]; omega
    refine ⟨sideFacet F hk e b false,sideFacet F hk e b true,
      by simp [sideFacet],?_⟩
    intro z
    constructor
    · intro h
      rcases facet_cases F hk e b z with ⟨l,hm,rfl⟩ | ⟨s,rfl⟩
      · exact False.elim h.1
      · cases s
        · exact .inl rfl
        · exact .inr rfl
    · rintro (rfl|rfl) <;> exact ⟨rfl,.inr hl⟩

include hk in
theorem linkRules : (pattern T F).LinkRules k (tile k e b) := by
  refine ⟨link_pure F hk e b,link_two F hk e b,?_⟩
  have across (j : ↥T.cuts) (hj : j.val ∈ Icc e.lo e.hi) (s : Bool) :
      (pattern T F).Across k (tile k e b) (sideFacet F hk e b s) (endFacet F e b j hj) :=
    ⟨(.inl j,prev k,s),rfl,⟨hj,.inr (prev_lt hk)⟩,⟨hj,.inl rfl⟩,rfl,.inr (prev_lt hk)⟩
  have symm : ∀ a a', (pattern T F).Across k (tile k e b) a a' →
      (pattern T F).Across k (tile k e b) a' a := by
    rintro a a' ⟨d,hd,hc,ha,ha'⟩
    exact ⟨d,hd,hc,ha',ha⟩
  apply Collar.Data.via symm (sideFacet F hk e b false)
  intro z
  rcases facet_cases F hk e b z with ⟨j,hj,rfl⟩ | ⟨s,rfl⟩
  · exact .single (across j hj false)
  · let j : ↥T.cuts := ⟨e.lo,e.left⟩
    have hj : j.val ∈ Icc e.lo e.hi := ⟨le_rfl,e.lt.le⟩
    exact .tail (.single (across j hj false)) (symm _ _ (across j hj s))
end Prism

namespace Capped
open Prism Band

theorem linkRules {k : ℕ} {T : Grid} (F : Cylinder k ≃ₜ Cylinder k)
    (L : Ambient k ≃L[ℝ] Ambient k) (hk : 3 ≤ k) (e : T.Edge) (b : Bool) :
    (model T F L).LinkRules k (.inl (tile k e b)) := by
  let D := pattern T F
  let c := tile k e b
  let i : {a // D.face a c} ↪ Tile k T ⊕ Bool :=
    ⟨fun a => .inl a.val,fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  refine (Prism.linkRules F hk e b).map (E := model T F L) ⟨rfl,.inl rfl⟩ i
    (fun _ => rfl) (fun _ _ => Iff.rfl) ?_
  rintro (a|a) h
  · exact ⟨⟨a,h⟩,rfl⟩
  · exact False.elim h

end Capped

namespace Pattern
variable {L X N Y : Type} {D : Pattern L X} {E : Pattern N Y} {k : ℕ} {P : Set X}

/-- A surviving top cell keeps its link when the other top cell is opened. -/
theorem LinkRules.survives {c : L} (H : D.Rules k ∅ P) (ht : D.dim c = k+1)
    (i : {a // a ≠ c} ↪ N)
    (dim : ∀ a, E.dim (i a) = D.dim a.val)
    (order : ∀ a b, E.face (i a) (i b) ↔ D.face a.val b.val)
    (below : ∀ a b, E.face b (i a) → b ∈ range i)
    (a : {a // a ≠ c}) (ha : D.face a.val a.val) (h : D.LinkRules k a.val) :
    E.LinkRules k (i a) := by
  have ne (x : {d // D.face d a.val}) : x.val ≠ c := by
    intro he
    rcases H.lower _ _ x.property with h'|h'
    · exact a.property (h'.symm.trans he)
    · rw [he,ht] at h'
      exact h'.not_ge (H.dim _)
  let j : {d // D.face d a.val} ↪ N := ⟨fun x => i ⟨x.val,ne x⟩,by
    intro x y hxy
    have he := congrArg Subtype.val (i.injective hxy)
    exact Subtype.ext he⟩
  refine h.map (E := E) ha j (fun x => dim ⟨_,ne x⟩)
    (fun x y => order ⟨_,ne x⟩ ⟨_,ne y⟩) ?_
  intro y hy
  obtain ⟨z,rfl⟩ := below a y hy
  exact ⟨⟨z.val,(order z a).mp hy⟩,rfl⟩

/-- With no cells set aside, every top path is retained. -/
theorem Rules.retained (H : D.Rules k ∅ P) : D.Retained k P ∅ := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro a _
    simpa using H.pure a
  · let G := D.carve univ ∅
    let old : D.Level (k+1) → G.Level (k+1) := fun a => ⟨⟨a.val,by simp⟩,a.property⟩
    have lift (a b : D.Level (k+1)) (hab : Relation.ReflTransGen (D.Neighbors k) a b) :
        Relation.ReflTransGen (G.Neighbors k) (old a) (old b) := by
      induction hab with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨d,hd,_,h₁,h₂⟩ := h
        exact ih.tail ⟨⟨d,by simp⟩,hd,fun ⟨_,he,_⟩ => he,h₁,h₂⟩
    intro a b
    exact lift ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩ (H.dual _ _)
end Pattern

namespace Holes
open Band
variable {k b : ℕ} (H : Holes k b) (P : Set (World k)) (s : Set (Fin b))

/-- Ordinary interior marks and the poles still to be opened. -/
def pending : Set (World k) := P ∪ H.pole '' sᶜ

theorem pending_finite (hp : P.Finite) : (H.pending P s).Finite :=
  hp.union ((Set.toFinite sᶜ).image H.pole)

theorem pole_injective : Function.Injective H.pole := by
  intro i j he
  by_contra hij
  have h := H.apart i j hij
  rw [he,dist_self] at h
  exact (add_pos (H.small i).1 (H.small j).1).not_gt h

variable (inter : ∀ x ∈ P, ∀ i, H.radius i < dist x (H.pole i))

include inter in
theorem pending_insert (i : Fin b) :
    H.pending P (insert i s) = H.pending P s \ {H.pole i} := by
  ext x
  constructor
  · rintro (hx|⟨j,hj,rfl⟩)
    · refine ⟨.inl hx,?_⟩
      intro h
      have lt := inter x hx i
      rw [show x = H.pole i from h,dist_self] at lt
      exact (H.small i).1.not_gt lt
    · have h₁ : j ≠ i := fun he => hj (.inl he)
      exact ⟨.inr ⟨j,fun h => hj (.inr h),rfl⟩,H.pole_injective.ne h₁⟩
  · rintro ⟨hx,ne⟩
    rcases hx with hx|⟨j,hj,rfl⟩
    · exact .inl hx
    exact .inr ⟨j,fun h => h.elim (fun he => ne (congrArg H.pole he)) hj,rfl⟩

include inter in
/-- Strict separation and finiteness leave room to open each hole without
moving any interior mark or entering any other closed cap. -/
theorem buffer (small : ∀ i, H.radius i < 1) (hp : P.Finite) (i : Fin b) :
    ∃ R, H.radius i < R ∧ R < 1 ∧
      Disjoint (Metric.closedBall (H.pole i) R) (H.pending P s \ {H.pole i}) ∧
      ∀ j, i ≠ j → Disjoint (Metric.closedBall (H.pole i) R)
        {x | dist x (H.pole j) ≤ H.radius j} := by
  classical
  let gap : {j // i ≠ j} → ℝ := fun j => dist (H.pole i) (H.pole j.val) - H.radius j.val
  let A := insert (1:ℝ) ((fun x => dist x (H.pole i)) '' P ∪ range gap)
  have ha : A.Finite := ((hp.image _).union (finite_range gap)).insert _
  have gt : ∀ x ∈ A, H.radius i < x := by
    rintro _ (rfl|⟨x,hx,rfl⟩|⟨j,rfl⟩)
    · exact small i
    · exact inter x hx i
    · exact lt_sub_iff_add_lt.mpr (H.apart i j.val j.property)
  have h1 : (1:ℝ) ∈ A := mem_insert _ _
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image ha.toFinset id ⟨1,ha.mem_toFinset.mpr h1⟩
  obtain ⟨R,hr,hR⟩ := exists_between (gt m (ha.mem_toFinset.mp hm))
  have bound (x) (hx : x ∈ A) : R < x :=
    hR.trans_le (show m ≤ x from hmin _ (ha.mem_toFinset.mpr hx))
  have disj (j) (h : i ≠ j) :
      Disjoint (Metric.closedBall (H.pole i) R) {x | dist x (H.pole j) ≤ H.radius j} := by
    have lt := lt_sub_iff_add_lt.mp (show R < dist (H.pole i) (H.pole j) - H.radius j from
      bound (gap ⟨j,h⟩) (.inr (.inr (mem_range_self _))))
    refine disjoint_left.mpr fun x hx h' => lt.not_ge ?_
    have hi := Metric.mem_closedBall.mp hx
    rw [dist_comm] at hi
    exact (dist_triangle _ x _).trans (add_le_add hi h')
  refine ⟨R,hr,bound _ h1,?_,disj⟩
  apply disjoint_left.mpr
  rintro x hx ⟨hx',hxi⟩
  rcases hx' with h|⟨j,_,rfl⟩
  · exact (bound _ (.inr (.inl ⟨x,h,rfl⟩))).not_ge (Metric.mem_closedBall.mp hx)
  · have hij : i ≠ j := fun he => hxi (congrArg H.pole he.symm)
    exact disjoint_left.mp (disj j hij) hx (show dist (H.pole j) (H.pole j) ≤ H.radius j by
      rw [dist_self]; exact (H.small j).1.le)

def IsCap {L : Type} (D : Pattern L (World k)) (a : L) (i : Fin b) : Prop :=
  D.core a = {x | dist x (H.pole i) < H.radius i} ∧
    D.body a = {x | dist x (H.pole i) ≤ H.radius i}

/-- At stage `s`, each already opened pole has a reserved round cell.
All the other poles still have the face structure needed for refinement. -/
structure Stage where
  L : Type
  finite : Finite L
  D : Pattern L (World k)
  S : Set L
  rules : D.Rules k ∅ (H.pending P s)
  fits : ∀ a, Fits Subtype.val (H.pending P s) (D.core a) (D.body a) (D.dim a)
  retained : D.Retained k (H.pending P s) S
  realized : ∀ i ∈ s, ∃ a ∈ S, H.IsCap D a i
  onlyCaps : ∀ a ∈ S, ∃ i ∈ s, H.IsCap D a i
  links : ∀ i ∉ s, ∃ a, D.dim a = k+1 ∧ H.pole i ∈ D.core a ∧ D.LinkRules k a

theorem start (hk : 3 ≤ k) (hp : P.Finite) : Nonempty (H.Stage P ∅) := by
  obtain ⟨T,F,L,hf,fit,mark⟩ := Capped.sphereData (by omega : 2 ≤ k)
    (H.pending P ∅) (H.pending_finite P ∅ hp)
  refine ⟨⟨_,inferInstance,Capped.model T F L,∅,hf,fit,hf.retained,by simp,by simp,?_⟩⟩
  intro i hi
  obtain ⟨e,t,he⟩ := mark (H.pole i) (.inr ⟨i,hi,rfl⟩)
  exact ⟨.inl (Prism.tile k e t),rfl,he,Capped.linkRules F L hk e t⟩

include inter in
theorem step (small : ∀ i, H.radius i < 1) (hk : 3 ≤ k) (odd : Odd k)
    (hp : P.Finite) (A : H.Stage P s) (i : Fin b) (hi : i ∉ s) :
    Nonempty (H.Stage P (insert i s)) := by
  let := A.finite
  obtain ⟨c,ht,pc,link⟩ := A.links i hi
  have pi' : H.pole i ∈ H.pending P s := .inr ⟨i,hi,rfl⟩
  have free : c ∉ A.S := fun hc =>
    disjoint_left.mp (A.retained.clear c hc) (A.D.core_in A.fits c pc) pi'
  obtain ⟨R,hr,h1,far,sep⟩ := H.buffer P s inter small hp i
  have clear : ∀ a ∈ A.S, Disjoint (Metric.closedBall (H.pole i) R) (A.D.body a) := by
    intro a ha
    obtain ⟨j,hj,_,h⟩ := A.onlyCaps a ha
    rw [h]
    exact sep j (fun he => hi (he.symm ▸ hj))
  obtain ⟨N,fin,E,q,f,hE,fit,_,core,body,_,dim,ord,below,fixed,kept,ret⟩ :=
    refineCollar k hk odd A.L _ (H.pending_finite P s hp) A.D A.rules A.fits A.S
      A.retained c free ht link (H.pole i) pi' pc (H.radius i) R (H.small i).1 hr h1 far clear
  have newCap : H.IsCap E q i := ⟨core,body⟩
  have oldCap (a : {a // a ≠ c}) (ha : a.val ∈ A.S) (j : Fin b)
      (cap : H.IsCap A.D a.val j) : H.IsCap E (f a) j :=
    ⟨(fixed a ha).1.trans cap.1,(fixed a ha).2.trans cap.2⟩
  refine ⟨⟨N,fin,E,insert q (f '' {a | a.val ∈ A.S}),?_,?_,?_,?_,?_,?_⟩⟩
  · rw [H.pending_insert P s inter i]; exact hE
  · rw [H.pending_insert P s inter i]; exact fit
  · rw [H.pending_insert P s inter i]; exact ret
  · rintro j (rfl|hj)
    · exact ⟨q,mem_insert _ _,newCap⟩
    obtain ⟨a,ha,cap⟩ := A.realized j hj
    let a' : {a // a ≠ c} := ⟨a,fun he => free (he ▸ ha)⟩
    exact ⟨f a',.inr ⟨a',ha,rfl⟩,oldCap a' ha j cap⟩
  · rintro _ (rfl|⟨a,ha,rfl⟩)
    · exact ⟨i,mem_insert _ _,newCap⟩
    obtain ⟨j,hj,cap⟩ := A.onlyCaps a.val ha
    exact ⟨j,.inr hj,oldCap a ha j cap⟩
  · intro j hj
    have hji : j ≠ i := fun he => hj (.inl he)
    have out : j ∉ s := fun h => hj (.inr h)
    obtain ⟨a,ha,pa,la⟩ := A.links j out
    have pj : H.pole j ∈ H.pending P s := .inr ⟨j,out,rfl⟩
    have ne : a ≠ c := by
      rintro rfl
      obtain ⟨g,_,_,_,hm⟩ := A.fits a
      exact H.pole_injective.ne hji ((hm _ pj pa).1.symm.trans (hm _ pi' pc).1)
    let a' : {a // a ≠ c} := ⟨a,ne⟩
    have refl := A.rules.meet a a _ pa (A.D.core_in A.fits a pa)
    exact ⟨f a',(dim a').trans ha,kept a' _ ⟨pj,H.pole_injective.ne hji⟩ pa,
      Pattern.LinkRules.survives A.rules ht f dim ord below a' refl la⟩

include inter in
theorem stages (small : ∀ i, H.radius i < 1) (hk : 3 ≤ k) (odd : Odd k)
    (hp : P.Finite) : Nonempty (H.Stage P s) := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => exact H.start P hk hp
  | @insert i t hi _ ih =>
    obtain ⟨A⟩ := ih
    exact H.step P t inter small hk odd hp A i hi

theorem domain_iff (A : H.Stage P univ) (x : World k) :
    x ∈ H.domain ↔ ∀ a ∈ A.S, x ∉ A.D.core a := by
  constructor
  · intro hx a ha
    obtain ⟨i,_,hc,_⟩ := A.onlyCaps a ha
    rw [hc]
    exact (hx i).not_gt
  · intro hx i
    obtain ⟨a,ha,hc,_⟩ := A.realized i (mem_univ _)
    exact le_of_not_gt fun h => hx a ha (hc.symm ▸ h)

theorem rim_iff (A : H.Stage P univ) (x : H.domain) :
    x ∈ H.rim ↔ ∃ a ∈ A.S, x.val ∈ A.D.body a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha,_,hb⟩ := A.realized i (mem_univ _)
    exact ⟨a,ha,by rw [hb]; exact hi.le⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,_,_,hb⟩ := A.onlyCaps a ha
    rw [hb] at hx
    exact ⟨i,le_antisymm hx (x.property i)⟩

theorem closed_rim : IsClosed H.rim := by
  rw [Holes.rim,ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const

/-- Restrict to the complement of the reserved open cells. The closed
cells meet the complement precisely along the prescribed round rims. -/
theorem present (hk : 3 ≤ k) (odd : Odd k) (small : ∀ i, H.radius i < 1) :
    Present k (fun x : H.domain => x.val.val) H.rim := by
  intro Q hq hd
  let P : Set (World k) := Subtype.val '' Q
  have hp : P.Finite := hq.image _
  have strict : ∀ x ∈ P, ∀ i, H.radius i < dist x (H.pole i) := by
    rintro _ ⟨x,hx,rfl⟩ i
    exact lt_of_le_of_ne (x.property i) fun h => disjoint_left.mp hd hx ⟨i,h.symm⟩
  obtain ⟨A⟩ := H.stages P univ strict small hk odd hp
  let := A.finite
  let : SimplyConnectedSpace (World k) :=
    (P202.Topology.spheresSimplyConnected (k+1) (by omega)).2
  have hu := H.domain_iff P A
  let : SimplyConnectedSpace H.domain := A.D.carve_connected H.domain A.S
    A.rules A.fits A.retained.top hu (by omega)
  have rules := A.D.carve_rules H.domain A.S A.rules A.fits A.retained.top hu
    H.rim (H.rim_iff P A) A.retained.pure A.retained.dual
  have fit := A.D.carve_fits H.domain A.S A.rules A.fits A.retained.top hu
  have res := (A.D.carve H.domain A.S).assemble rules fit H.closed_rim
  have eq : (Subtype.val : H.domain → World k) ⁻¹' H.pending P univ = Q := by
    rw [pending,compl_univ,image_empty,union_empty]
    exact preimage_image_eq _ Subtype.val_injective
  rw [eq] at res
  exact res

/-- Separate the round boundary components, with their original labels. -/
theorem rimHomeomorph (small : ∀ i, H.radius i < 1) :
    ∃ e : (Fin b × ↥(Sphere (k+1))) ≃ₜ H.rim,
      ∀ i u, dist (e (i,u)).val.val (H.pole i) = H.radius i := by
  choose f emb body core using fun i =>
    Radial.cap_exists (H.pole i) (H.small i).1 (small i).le
  let g := fun i (u : ↥(Sphere (k+1))) => f i (boundaryInclusion _ u)
  have level (i) : range (g i) = {x | dist x (H.pole i) = H.radius i} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      have le : dist (g i u) (H.pole i) ≤ H.radius i := by
        change g i u ∈ {x | dist x (H.pole i) ≤ H.radius i}
        rw [← body]
        exact mem_range_self _
      apply le.antisymm
      by_contra! lt
      have mem : g i u ∈ {x | dist x (H.pole i) < H.radius i} := lt
      rw [← core] at mem
      obtain ⟨v,hv,he⟩ := mem
      have h : v = boundaryInclusion _ u := (emb i).injective he
      subst v
      have hu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
      exact hu.not_lt hv
    · intro h
      change dist x (H.pole i) = H.radius i at h
      have hx : x ∈ range (f i) := by rw [body]; exact h.le
      obtain ⟨v,rfl⟩ := hx
      rcases (Metric.mem_closedBall.mp v.property).lt_or_eq with hv|hv
      · have hm : f i v ∈ f i '' {v | ‖v.val‖ < 1} :=
          ⟨v,by simpa only [dist_zero_right,mem_ofPred_eq] using hv,rfl⟩
        rw [core] at hm
        exact (h.not_lt hm).elim
      · exact ⟨⟨v.val,Metric.mem_sphere.mpr hv⟩,rfl⟩
  have dist_eq (i u) : dist (g i u) (H.pole i) = H.radius i :=
    show g i u ∈ {x | dist x (H.pole i) = H.radius i} by
      rw [← level]
      exact mem_range_self _
  have far (i u j) (h : i ≠ j) : H.radius j < dist (g i u) (H.pole j) := by
    have h' := (H.apart i j h).trans_le (dist_triangle _ (g i u) _)
    rw [dist_comm (H.pole i),dist_eq] at h'
    exact lt_of_add_lt_add_left h'
  have mem (i u) : g i u ∈ H.domain := by
    intro j
    rcases eq_or_ne i j with rfl|ne
    · exact (dist_eq _ _).ge
    exact (far i u j ne).le
  let a : (Fin b × ↥(Sphere (k+1))) → H.rim := fun p =>
    ⟨⟨_,mem p.1 p.2⟩,p.1,dist_eq _ _⟩
  have bij : Function.Bijective a := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      have e : g i u = g j v := congrArg (fun x : H.rim => x.val.val) h
      have same : i = j := by
        by_contra ne
        exact (far i u j ne).ne (by rw [e,dist_eq])
      subst j
      have he : boundaryInclusion _ u = boundaryInclusion _ v := (emb i).injective e
      have hv := congrArg Subtype.val he
      exact Prod.ext rfl (Subtype.ext hv)
    · rintro ⟨x,i,hx⟩
      have h : x.val ∈ range (g i) := by rw [level]; exact hx
      obtain ⟨u,hu⟩ := h
      exact ⟨(i,u),Subtype.ext (Subtype.ext hu)⟩
  have ca : Continuous a := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (f i).continuous.comp (continuous_subtype_val.subtype_mk _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a bij) ca,dist_eq⟩

end Holes

/-- A concrete model with one labeled sphere per hole, chosen before the
finite set of interior marks. -/
theorem puncturedSphereModel (k : ℕ) (hk : 3 ≤ k) (odd : Odd k) (b : ℕ) :
    ∃ (H : Holes k b) (e : (Fin b × ↥(Sphere (k+1))) ≃ₜ H.rim),
      (∀ i u, dist (e (i,u)).val.val (H.pole i) = H.radius i) ∧
      Present k (fun x : H.domain => x.val.val) H.rim := by
  obtain ⟨H,_,hs⟩ := smallHolesExist k b (Band.north k)
  obtain ⟨e,he⟩ := H.rimHomeomorph hs
  exact ⟨H,e,he,H.present hk odd hs⟩

theorem puncturedSpheresExist : puncturedSpheres := by
  intro k hk odd b
  obtain ⟨H,_,_,h⟩ := puncturedSphereModel k hk odd b
  exact ⟨H,h⟩

end IndexGeometry.TOP08.MonoCells
