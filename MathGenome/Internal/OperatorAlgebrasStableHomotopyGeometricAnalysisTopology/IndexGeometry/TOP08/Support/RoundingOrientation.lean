import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingBoundarySigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingCenterSigns
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceOrient
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointTopology.HandleData IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
open SmoothManifolds.OrientationData SmoothManifolds.OrientationCoverData
open SmoothManifolds.OrientationCover JointTopology.Surgery.TraceCharts
namespace IndexGeometry.TOP08.Surgery.Rounding
open private liftRays RaysContinuous along_of_lift from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceOrient

open BoundarySigns (CoverSpace)

variable {M : Geometry.Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
    (P : Presentation A G)

private def segmentDisk {n : ℕ} (a : D n) (t : unitInterval) (x : D n) : D n :=
  ⟨(1-t.val) • a.val + t.val • x.val, by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
      Real.norm_of_nonneg t.property.1]
    exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) a.property)
      (mul_le_of_le_one_right t.property.1 x.property)).trans (by simp)⟩

private theorem liftBlock (j : D p × D q → P.W) (hj : Continuous j)
    (a : D p × D q) (u : CoverSpace P.W) (hu : projection P.W.presentation u = j a) :
    ∃ r : ∀ y, DeterminantRay P.W.presentation (j y),
      Continuous (fun y => (⟨j y,r y⟩ : CoverSpace P.W)) ∧
      (⟨j a,r a⟩ : CoverSpace P.W) = u := by
  let H := fun z : unitInterval × (D p × D q) =>
    j (segmentDisk a.1 z.1 z.2.1,segmentDisk a.2 z.1 z.2.2)
  have hc : Continuous H := by unfold H segmentDisk; fun_prop
  have hz (y) : H (0,y) = projection P.W.presentation u := by
    rw [hu]
    apply congrArg j
    exact Prod.ext (Subtype.ext (by simp [segmentDisk])) (Subtype.ext (by simp [segmentDisk]))
  have ho (y) : H (1,y) = j y := by
    apply congrArg j
    exact Prod.ext (Subtype.ext (by simp [segmentDisk])) (Subtype.ext (by simp [segmentDisk]))
  obtain ⟨r,hr,he⟩ := liftRays (S := P.W.presentation) j H hc (fun _ => u)
    continuous_const hz ho
  refine ⟨r,hr,he a fun t => ?_⟩
  apply congrArg j
  exact Prod.ext (Subtype.ext (by simp [segmentDisk, sub_smul]))
    (Subtype.ext (by simp [segmentDisk, sub_smul]))

private theorem liftCylinder (j : M × unitInterval → P.W) (hj : Continuous j)
    (u : M → CoverSpace P.W) (hc : Continuous u)
    (hu : ∀ x, projection P.W.presentation (u x) = j (x,0)) :
    ∃ l : ∀ y, DeterminantRay P.W.presentation (j y),
      Continuous (fun y => (⟨j y,l y⟩ : CoverSpace P.W)) ∧
      ∀ x : M, (⟨j (x,0),l (x,0)⟩ : CoverSpace P.W) = u x := by
  let H := fun z : unitInterval × (M × unitInterval) => j (z.2.1,z.1 * z.2.2)
  have c : Continuous H := by unfold H; fun_prop
  obtain ⟨l,hl,he⟩ := liftRays (S := P.W.presentation) j H c (u ∘ Prod.fst)
    (hc.comp continuous_fst) (by intro y; simp [H,hu]) (by intro y; simp [H])
  exact ⟨l,hl,fun x => he (x,0) (by intro t; simp [H])⟩

private theorem descend (l : M × unitInterval → CoverSpace P.W)
    (r : D p × D q → CoverSpace P.W)
    (hl : Continuous l) (hr : Continuous r)
    (pl : ∀ x, projection P.W.presentation (l x) = P.body (cylinder A x))
    (pr : ∀ x, projection P.W.presentation (r x) = P.body (block A x))
    (eq : ∀ z : Foot p q, l (A.a z,1) = r (edge z.1,z.2)) :
    ∃ w : SmoothManifolds.OrientationData.Orientation P.W.presentation, ∀ x,
      (⟨bottom G P x,w.val (bottom G P x)⟩ : CoverSpace P.W) = l (x,0) := by
  let f := Sum.elim l r
  have rel : ∀ a b, glue (fun z => (A.a z,(1 : unitInterval)))
      (fun z => (edge z.1,z.2)) a b → f a = f b := by
    rintro _ _ ⟨z,rfl,rfl⟩
    exact eq z
  let g : Trace A → CoverSpace P.W := Quot.lift f rel
  have cg : Continuous g := continuous_quot_lift rel (continuous_sum_dom.mpr ⟨hl,hr⟩)
  have pg (z) : projection P.W.presentation (g z) = P.body z := by
    induction z using Quot.inductionOn with
    | _ z => cases z with
      | inl a => exact pl a
      | inr b => exact pr b
  have sec (x : P.W) : ∃ v : DeterminantRay P.W.presentation x,
      (⟨x,v⟩ : CoverSpace P.W) = g (P.body.symm x) := by
    have h := (pg (P.body.symm x)).trans (P.body.apply_symm_apply x)
    generalize g (P.body.symm x) = y at h ⊢
    obtain ⟨y,v⟩ := y
    change y = x at h
    subst y
    exact ⟨v,rfl⟩
  choose w hw using sec
  refine ⟨⟨w,rayField_continuous_of_section w ?_⟩,?_⟩
  · rw [funext hw]
    exact cg.comp P.body.symm.continuous
  · intro x
    change (⟨_,w _⟩ : CoverSpace P.W) = _
    rw [hw]
    simp only [bottom,Function.comp_apply,P.body.symm_apply_apply]
    rfl

private theorem agreeWall
    (l : M × unitInterval → CoverSpace P.W) (r : D p × D q → CoverSpace P.W)
    (hl : Continuous l) (hr : Continuous r)
    (meet : ∀ z : Foot p q, projection P.W.presentation (l (A.a z,1)) =
      projection P.W.presentation (r (edge z.1,z.2)))
    (x : S p) (base : l (A.a (x,center q),1) = r (edge x,center q))
    (other : p = 0 → ∀ y : S p, x ≠ y →
      l (A.a (y,center q),1) = r (edge y,center q)) :
    ∀ z : Foot p q, l (A.a z,1) = r (edge z.1,z.2) := by
  have cov := isCovering_projection (S := P.W.presentation)
  have ce : Continuous (@edge p) := by unfold edge; fun_prop
  have left : Continuous (fun z : Foot p q => l (A.a z,1)) :=
    hl.comp (A.embedding.continuous.prodMk continuous_const)
  have right : Continuous (fun z : Foot p q => r (edge z.1,z.2)) :=
    hr.comp ((ce.comp continuous_fst).prodMk continuous_snd)
  have axis (y : S p) : l (A.a (y,center q),1) = r (edge y,center q) := by
    by_cases hp : p = 0
    · by_cases e : x = y
      · exact e ▸ base
      exact other hp y e
    have : PreconnectedSpace (S p) := isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (by simp [V, Nat.pos_of_ne_zero hp])) _ _)
    have c : Continuous (fun z : S p => (z,center q)) := continuous_id.prodMk continuous_const
    exact congrFun (cov.eq_of_comp_eq (left.comp c) (right.comp c)
      (funext fun z => meet (z,center q)) x base) y
  have : PreconnectedSpace (D q) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    change IsPreconnected {y : V (q+1) | ‖y‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using
      (convex_closedBall (0 : V (q+1)) 1).isPreconnected
  intro z
  have c : Continuous (fun v : D q => (z.1,v)) := continuous_const.prodMk continuous_id
  exact congrFun (cov.eq_of_comp_eq (left.comp c) (right.comp c)
    (funext fun v => meet (z.1,v)) (center q) (axis z.1)) z.2

/-- The only possible obstruction to extending a prescribed lift of the
incoming end is the comparison between the two centers of a one-handle. -/
theorem extendRays
    (hc : Continuous (cylinder A)) (hb : Continuous (block A))
    (meet : ∀ z : Foot p q, cylinder A (A.a z,1) = block A (edge z.1,z.2))
    (u : M → CoverSpace P.W) (cu : Continuous u)
    (pu : ∀ x, projection P.W.presentation (u x) = bottom G P x)
    (compare : p = 0 →
      ∀ (l : ∀ z, DeterminantRay P.W.presentation (P.body (cylinder A z)))
        (r : ∀ z, DeterminantRay P.W.presentation (P.body (block A z))),
      Along P.W.presentation (P.body ∘ cylinder A) l →
      Along P.W.presentation (P.body ∘ block A) r →
      (∀ x, (⟨bottom G P x,l (x,0)⟩ : CoverSpace P.W) = u x) →
      ∀ x y : S p, x ≠ y →
      HEq (l (core A x,1)) (r (edge x,center q)) →
      HEq (l (core A y,1)) (r (edge y,center q))) :
    ∃ w : SmoothManifolds.OrientationData.Orientation P.W.presentation, ∀ x,
      (⟨bottom G P x,w.val (bottom G P x)⟩ : CoverSpace P.W) = u x := by
  obtain ⟨l,hl,el⟩ := liftCylinder P (P.body ∘ cylinder A)
    (P.body.continuous.comp hc) u cu pu
  let L := fun z => (⟨P.body (cylinder A z),l z⟩ : CoverSpace P.W)
  obtain ⟨x₀,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (p+1))) (r := 1)).mpr zero_le_one
  let x : S p := ⟨x₀,hx⟩
  have e (y : S p) : P.body (cylinder A (core A y,1)) =
      P.body (block A (edge y,center q)) := congrArg P.body (meet (y,center q))
  obtain ⟨r,hr,er⟩ := liftBlock P (P.body ∘ block A) (P.body.continuous.comp hb)
    (edge x,center q) (L (core A x,1)) (e x)
  let R := fun z => (⟨P.body (block A z),r z⟩ : CoverSpace P.W)
  have eq := agreeWall P L R hl hr (fun z => congrArg P.body (meet z)) x er.symm
    (fun hp y hy => Sigma.ext (e y) (compare hp l r
      (along_of_lift (S := P.W.presentation) (j := P.body ∘ cylinder A) (r := l) hl)
      (along_of_lift (S := P.W.presentation) (j := P.body ∘ block A) (r := r) hr)
      el x y hy (Sigma.mk.inj er.symm).2))
  obtain ⟨w,hw⟩ := descend P L R hl hr (fun _ => rfl) (fun _ => rfl) eq
  exact ⟨w,fun y => (hw y).trans (el y)⟩

open SmoothManifolds.OrientationResults IndexGeometry.GEO12.Atlas
open IndexGeometry.TOP08.Atlas Filter
open scoped Classical

abbrev Intrinsic (B : Geometry.Space) := SmoothManifolds.OrientationData.Orientation B.presentation

open private basisRay basisRay_change from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingBoundarySigns

def raySign (w : Intrinsic M) (x : M) (b : Frame M x) : ℝ :=
  if w.val x = basisRay x b then 1 else -1

lemma raySign_change (w : Intrinsic M) (x : M) (a b : Frame M x) :
    raySign w x b = (if 0 < (a.toMatrix b).det then 1 else -1) * raySign w x a := by
  unfold raySign
  rw [basisRay_change x a b]
  have ne := Module.Ray.ne_neg_self (basisRay x a)
  rcases determinant_ray_eq_or_neg M.presentation x (w.val x) (basisRay x a) with h|h <;>
    by_cases ht : 0 < (a.toMatrix b).det <;> simp [ht,h,ne,Ne.symm ne]

set_option maxHeartbeats 1000000 in
lemma raySign_chart (w : Intrinsic M) (x : M) :
    ∀ᶠ y in 𝓝 x, raySign w y (chartFrame M x y) = raySign w x (chartFrame M x x) := by
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists M.presentation
  let c := chart M x
  have hc := M.compatible (chart_mem_atlas _ x)
  have hx : x ∈ c.source := mem_chart_source _ _
  have eq (y : c.source) : Module.Ray.map (determinantCoordinates K c hc y)
      (basisRay y.val (chartFrame M x y.val)) =
      rayOfNeZero ℝ _ (standardDeterminantVector_ne_zero M.dim) := by
    unfold basisRay
    rw [Module.Ray.map_apply]
    congr 1
    rw [chartWedge K x y, determinantCoordinates_coordinateVector]
  have ev := (IsLocallyConstant.iff_eventually_eq _).mp (w.property K c hc) ⟨x,hx⟩
  rw [← map_nhds_subtype_coe_eq_nhds hx (c.open_source.mem_nhds hx)]
  apply eventually_map.mpr
  filter_upwards [ev] with y hy
  have iff : w.val y.val = basisRay y.val (chartFrame M x y.val) ↔
      w.val x = basisRay x (chartFrame M x x) := by
    rw [← (Module.Ray.map (determinantCoordinates K c hc y)).injective.eq_iff,
      ← (Module.Ray.map (determinantCoordinates K c hc ⟨x,hx⟩)).injective.eq_iff,
      eq y, eq ⟨x,hx⟩, hy]
  exact if_congr iff rfl rfl

set_option maxHeartbeats 800000 in
lemma chartDetContinuous {U : Set M} (ho : IsOpen U) (b : ∀ x, Frame M x)
    (hb : FrameOn M U b) (x : M) (hx : x ∈ U) :
    ContinuousAt (fun y => ((chartFrame M x y).toMatrix (b y)).det) x := by
  let f := fun y => (chartFrame M x y).toMatrix (b y)
  have h : ContinuousAt f x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have he : x ∈ (triv M x).baseSet := mem_chart_source _ _
    have h' := contMDiffAt_localFrameCoeff (I := M.model) (e := triv M x)
      (s := fun y => b y j) (Pi.basisFun ℝ (Fin M.dim)) he
      ((hb j).contMDiffAt (ho.mem_nhds hx)) i
    apply h'.continuousAt.congr_of_eventuallyEq
    filter_upwards [(triv M x).open_baseSet.mem_nhds he] with y hy
    simp only [f, Module.Basis.toMatrix_apply, chartFrame, dite_eq_left hy]
    exact ((triv M x).localFrameCoeff_apply_of_mem_baseSet (I := M.model)
      (s := fun y => b y j) (Pi.basisFun ℝ (Fin M.dim)) hy i).symm
  exact (continuous_id.matrix_det.continuousAt.comp h)

def fromIntrinsic (w : Intrinsic M) : GEO12.Orientation M where
  sign := raySign w
  unit := by intro x b; unfold raySign; split <;> simp
  change := raySign_change w
  continuous := by
    intro U ho b hb x hx
    apply ContinuousAt.continuousWithinAt
    apply (show ContinuousAt (fun _ : M => raySign w x (b x)) x from continuousAt_const).congr_of_eventuallyEq
    have h := chartDetContinuous ho b hb x hx
    have hn : ((chartFrame M x x).toMatrix (b x)).det ≠ 0 :=
      ((chartFrame M x x).isUnit_det (b x)).ne_zero
    rcases hn.lt_or_gt with he|he
    · filter_upwards [raySign_chart w x,h.eventually (gt_mem_nhds he)] with y hy hd
      rw [raySign_change w y (chartFrame M x y), raySign_change w x (chartFrame M x x),
        if_neg (not_lt.mpr (le_of_lt hd)),if_neg (not_lt.mpr he.le),hy]
    · filter_upwards [raySign_chart w x,h.eventually (lt_mem_nhds he)] with y hy hd
      rw [raySign_change w y (chartFrame M x y), raySign_change w x (chartFrame M x x),
        if_pos hd,if_pos he,hy]

lemma fits_sign (o : GEO12.Orientation M) (w : Intrinsic P.W)
    (h : CenterSigns.Fits P o (fun x => w.val (bottom G P x))) :
    EndSign M P.W (bottom G P) P.traceDim o (fromIntrinsic w) (-1) := by
  intro x b v hv
  obtain ⟨a,ha,hb,he⟩ := h x b v hv
  refine ⟨a,ha,hb,?_⟩
  have test : w.val (bottom G P x) = basisRay _ a ↔ o.sign x b = -1 := by
    rw [← he]
    exact ⟨fun e => ⟨wedge_ne _ a,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
  change raySign w _ a = _
  unfold raySign
  rw [if_congr test rfl rfl]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit x b) with e|e <;> norm_num [e]

/-- Extend a compatible orientation to the rounded trace and orient its
outgoing level, with the outward vector first at each marked end. -/
theorem orientation : orientationType := by
  intro M p q A G hf hi P hc hb ht meet em en o ho
  have left (x : M) : bottom G P x ∈ P.W.model.boundary P.W := by
    rw [P.boundary]
    exact Or.inl (Or.inl ⟨x,rfl⟩)
  have right (x : P.N) : topEnd G P x ∈ P.W.model.boundary P.W := by
    rw [P.boundary]
    exact Or.inl (Or.inr ⟨P.level.symm x,rfl⟩)
  obtain ⟨s,cs,hs⟩ := BoundarySigns.incoming M P.W _ P.traceDim em left o
  have fit : CenterSigns.Fits P o s := hs
  obtain ⟨w,hw⟩ := extendRays P hc.continuous hb.continuous meet
    (fun x => ⟨bottom G P x,s x⟩) cs (fun _ => rfl) (by
      intro hp l r hl hr el
      apply CenterSigns.comparison A G hf hi P hc hb ht meet em o ho hp l r hl hr
      have e : (fun x => l (x,0)) = s := funext fun x => eq_of_heq (Sigma.mk.inj (el x)).2
      rw [e]
      exact fit)
  have e : (fun x => w.val (bottom G P x)) = s :=
    funext fun x => eq_of_heq (Sigma.mk.inj (hw x)).2
  obtain ⟨n,hn⟩ := BoundarySigns.outgoing P.N P.W _ (P.levelDim ▸ P.traceDim) en right (fromIntrinsic w)
  exact ⟨fromIntrinsic w,n,fits_sign P o w (e.symm ▸ fit),hn⟩

end IndexGeometry.TOP08.Surgery.Rounding
