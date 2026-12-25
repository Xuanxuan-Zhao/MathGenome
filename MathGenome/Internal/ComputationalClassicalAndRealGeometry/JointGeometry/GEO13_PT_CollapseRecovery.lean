import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT_CollapseRecovery
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.Smooth JointGeometry.RelativeSmoothing
open _root_.Specs.JointGeometry.GEO13_Tube
open _root_.Specs.JointGeometry.GEO13_Bordism (onePiece)
open SmoothManifolds.ModelData SmoothManifolds.EmbeddedData
open SmoothManifolds.MapData SmoothManifolds.FiniteRegularityData
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition normalZero)
open Set Filter Matrix Topology
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_comp)
open scoped unitInterval ContDiff Topology Matrix.Norms.Elementwise

noncomputable section

open private gauss tube projectorMatrix projectorMatrix_mulVec gauss_unique
  onePieceDiffeomorph embeddedImage innerImage innerImage_open closedDisk_mem_tube
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private diskClass_eq_basepoint_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private finiteToUniversal_closedEmbedding from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private ambientBaseExtension from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube

variable {d n : ℕ} {E : Embedded d n}

private def dilation {q : ℕ} (L : ℝ) : Euclidean q →L[ℝ] Euclidean q :=
  L • ContinuousLinearMap.id ℝ _

private theorem cubePoint_extent {q : ℕ} (L : ℝ) (y : Fin q → I) :
    cubePoint L y = dilation L (cubePoint 1 y) := by
  ext i
  simp [cubePoint, dilation]

private theorem cubePoint_toCube {q : ℕ} (L : ℝ) (x : Euclidean q)
    (hx : ∀ i, |x i| < 1) : cubePoint L (toCube x) = dilation L x := by
  funext i
  have hi : (x i + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(abs_lt.mp (hx i)).1], by linarith [(abs_lt.mp (hx i)).2]⟩
  change L * (2 * ((Set.projIcc 0 1 zero_le_one ((x i + 1) / 2) : I) : ℝ) - 1) =
    L * x i
  rw [Set.projIcc_of_mem zero_le_one hi]
  change L * (2 * ((x i + 1) / 2) - 1) = _
  ring

private theorem dilation_embedding {q : ℕ}
    (S : Manifold q .euclidean (Euclidean q))
    (hS : euclideanChart q ∈ S.smoothStructure.val) {L : ℝ} (hL : L ≠ 0) :
    IsSmoothEmbedding S S (dilation L) := by
  let j : Euclidean q →L[ℝ] Euclidean q := dilation L
  have hleft : Function.LeftInverse (dilation L⁻¹ : Euclidean q →L[ℝ] Euclidean q) j := by
    intro x
    change L⁻¹ • (L • x) = x
    rw [smul_smul, inv_mul_cancel₀ hL, one_smul]
  have hchart (p : Euclidean q) : ChartContDiffAt ⊤ (euclideanChart q) (euclideanChart q) j p :=
    ⟨univ, isOpen_univ, mem_univ _, j, j.contDiff.contDiffOn, Filter.EventuallyEq.rfl⟩
  have hs : JointGeometry.Smooth.IsSmoothMap S S j := by
    intro p
    exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1 j p).mpr
      ⟨j.continuous.continuousAt, euclideanChart q, hS, euclideanChart q, hS,
        mem_univ _, mem_univ _, hchart p⟩
  refine ⟨hs, hleft.injective, ?_, ?_⟩
  · intro p
    have hJ : chartDerivative (euclideanChart q) (euclideanChart q) j p = j :=
      coordinateDerivative_eq _ _ _ (mem_univ _) _ ⟨j, j.hasFDerivAt, Filter.EventuallyEq.rfl⟩
    have hreg := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ j le_top hs
    apply (SmoothManifolds.MapClasses.chart_invariants S S j hreg p
      (euclideanChart q) (euclideanChart q) hS hS (mem_univ _) (mem_univ _)).2.1.mpr
    rw [hJ]
    exact hleft.injective
  · let hj : IsEmbedding j :=
      IsEmbedding.of_leftInverse hleft (dilation L⁻¹).continuous j.continuous
    exact ⟨hj.toHomeomorph, fun _ => rfl⟩

private theorem dilatedEmbedding (E : Embedded d n) {L : ℝ} (hL : L ≠ 0) :
    ∃ (F : Embedded d n) (e : Diffeomorph E.manifold F.manifold),
      F.carrier = dilation L '' E.carrier ∧
      ∀ p : E.carrier, (e.toEquiv p).val = dilation L p.val := by
  let : CompactSpace E.carrier := isCompact_iff_compactSpace.mp E.compact
  have hj := SmoothManifolds.TransversePreimage.smoothEmbedding_comp E.manifold E.ambient E.ambient
    Subtype.val (dilation L) E.embedding (dilation_embedding E.ambient E.standard hL)
  obtain ⟨F, e, hF, he⟩ := embeddedImage E.manifold E.ambient E.standard
    (dilation L ∘ Subtype.val) hj
  exact ⟨F, e, hF.trans (by rw [Set.range_comp, Subtype.range_val]), he⟩

private theorem gaussProjector_extension (U : Placement E) (G : GaussMap E) :
    ∃ P : Euclidean (d + n) → Matrix (Fin (d + n)) (Fin (d + n)) ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) P U.tube.neighborhood ∧
      ∀ y : U.tube.neighborhood, P y.val = (G.toContinuousMap (U.tube.base y)).val := by
  classical
  let P := fun y => if hy : y ∈ U.tube.neighborhood
    then (G.toContinuousMap (U.tube.base ⟨y, hy⟩)).val else 0
  have hP (y : U.tube.neighborhood) : P y.val =
      (G.toContinuousMap (U.tube.base y)).val := dite_eq_left y.property
  refine ⟨P, ?_, hP⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let y : U.tube.neighborhood := ⟨x, hx⟩
  obtain ⟨c, hc, hpc⟩ := E.manifold.smoothStructure.property.1.1 (U.tube.base y)
  let a := (euclideanChart (d + n)).subtypeRestr
    (s := ⟨U.tube.neighborhood, U.tube.openNeighborhood⟩) ⟨y⟩
  have ha : a ∈ openSubsetAtlas E.ambient.smoothStructure.val _ U.tube.openNeighborhood :=
    ⟨⟨y⟩, euclideanChart (d + n), E.standard, rfl⟩
  have hay : y ∈ a.source := by
    dsimp only [a]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  obtain ⟨W, hW, hyW, b, hb, hbEq⟩ := (U.tube.smoothBase y).2 a ha c hc hay hpc
  obtain ⟨V, hV, hyV, k, hk, hkEq⟩ :=
    ((tube E).isProjector.2.2.2 (Pi.single j 1) (U.tube.base y)).2 c hc hpc
  have hbEq' : (fun z : U.tube.neighborhood => b z.val) =ᶠ[𝓝 y]
      fun z => (c (U.tube.base z)).val := hbEq
  have hbx : b x ∈ V := hbEq'.eq_of_nhds.symm ▸ hyV
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => k (b z) i) x :=
    (contDiffAt_pi.mp (hk.contDiffAt (hV.mem_nhds hbx)) i).comp x
      (hb.contDiffAt (hW.mem_nhds hyW))
  apply hs.congr_of_eventuallyEq
  have hloc : (fun z : U.tube.neighborhood => P z.val i j) =ᶠ[𝓝 y]
      fun z => k (b z.val) i := by
    filter_upwards [hbEq', hkEq.comp_tendsto (U.tube.smoothBase y).1] with z hz hbz
    change k (c (U.tube.base z)).val = (tube E).projector (U.tube.base z) (Pi.single j 1) at hbz
    rw [hP, gauss_unique (G := G) (G' := gauss E), hz, hbz]
    change projectorMatrix E (U.tube.base z) i j = _
    rfl
  exact (U.tube.openNeighborhood.isOpenEmbedding_subtypeVal.map_nhds_eq y) ▸
    (eventually_map.mpr hloc)

private theorem gaussLift_disk {G : GaussMap E} {U : Placement E} {A : NormalMap G (d + n)}
    {g : CubicalLoop (d + n) (thomStage n)}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hA : ∀ p, A.classifying p = G.toContinuousMap p ∧
      A.matrix p = (G.toContinuousMap p).val)
    (hg : IsCollapse U A g) (hv : ∀ y, finiteToUniversalThom n (d + n) (v y) = g y)
    {x : Euclidean (d + n)} (z : NormalTotal E.manifold Subtype.val)
    (hz : squaredLength z.val.2 ≤ U.radius ^ 2)
    (hx : dilation U.extent x = normalAddition E.manifold Subtype.val z) :
    (∀ i, |x i| < 1) ∧ ∃ p : Disk n (Fin (d + n)),
      p.val.val.1 = G.toContinuousMap z.val.1 ∧
      p.val.val.2 = U.radius⁻¹ • z.val.2 ∧ v (toCube x) = diskClass onSphere p := by
  have hi (i : Fin (d + n)) : |x i| < 1 := by
    have hh := U.inside z hz i
    rw [← hx] at hh
    change |U.extent * x i| < U.extent at hh
    rw [abs_mul, abs_of_pos U.extent_pos] at hh
    exact (mul_lt_mul_iff_right₀ U.extent_pos).mp (by simpa only [mul_one] using hh)
  obtain ⟨p, hP, hvec, hpg⟩ := hg.1 (toCube x) z hz ((cubePoint_toCube _ x hi).trans hx)
  refine ⟨hi, p, hP.trans (hA _).1, ?_, ?_⟩
  · have hnormal : z.val.2 ∈ plane (G.toContinuousMap z.val.1) :=
      (G.plane_eq _).symm ▸ z.property
    rw [hvec, (hA _).2, (UniversalBundle.memPlane _ _).mp hnormal]
  · exact (finiteToUniversal_closedEmbedding n (d + n)).injective ((hv _).trans hpg)

private theorem gaussLift_smooth {G : GaussMap E} {U : Placement E} {A : NormalMap G (d + n)}
    {g : CubicalLoop (d + n) (thomStage n)}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hA : ∀ p, A.classifying p = G.toContinuousMap p ∧
      A.matrix p = (G.toContinuousMap p).val)
    (hg : IsCollapse U A g) (hv : ∀ y, finiteToUniversalThom n (d + n) (v y) = g y) :
    let V := dilation U.extent ⁻¹' innerImage U
    IsOpen V ∧
    (∀ x ∈ V, (∀ i, |x i| < 1) ∧ v (toCube x) ≠ basepoint onSphere) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap v) V := by
  let L : Euclidean (d + n) →L[ℝ] Euclidean (d + n) := dilation U.extent
  let V := L ⁻¹' innerImage U
  obtain ⟨P, hPdiff, hP⟩ := gaussProjector_extension U G
  obtain ⟨B, hBdiff, hB⟩ := ambientBaseExtension E.manifold E.ambient E.standard E.embedding.1 U.tube
  let w (x : Euclidean (d + n)) := U.radius⁻¹ • (L x - B (L x))
  let a (x : Euclidean (d + n)) := 1 - squaredLength (w x)
  have hlift (x : Euclidean (d + n)) (hxV : x ∈ V) : ∃ (z : NormalTotal E.manifold Subtype.val)
      (p : Disk n (Fin (d + n))),
      squaredLength z.val.2 < U.radius ^ 2 ∧ (∀ i, |x i| < 1) ∧
      L x ∈ U.tube.neighborhood ∧
      p.val.val.1.val = P (L x) ∧ p.val.val.2 = w x ∧
      p.val.val.2 = U.radius⁻¹ • z.val.2 ∧ v (toCube x) = diskClass onSphere p := by
    obtain ⟨z, hz, hx⟩ := hxV
    obtain ⟨hi, p, hp, hpw, hpx⟩ := gaussLift_disk hA hg hv z hz.le hx
    let zz : normalDisk E.manifold U.tube.radius := ⟨z, closedDisk_mem_tube U ⟨z, hz.le⟩⟩
    let y := U.tube.addition zz
    have hy : y.val = L x := (U.tube.addition_eq zz).trans hx.symm
    have hb : U.tube.base y = z.val.1 := by
      rw [U.tube.base_eq, show y = U.tube.addition zz from rfl, U.tube.addition.symm_apply_apply]
    refine ⟨z, p, hz, hi, hy ▸ y.property, ?_, ?_, hpw, hpx⟩
    · rw [← hy, hP, hb, hp]
    · rw [hpw]
      change U.radius⁻¹ • z.val.2 = U.radius⁻¹ • (L x - B (L x))
      rw [← hy, hB, hb, hy, hx]
      simp [normalAddition]
  refine ⟨(innerImage_open U).preimage L.continuous, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, p, hz, hi, _, _, _, hw, hp⟩ := hlift x hx
    refine ⟨hi, ?_⟩
    rw [hp]
    intro h
    have he : squaredLength p.val.val.2 = 1 := (diskClass_eq_basepoint_iff p).mp h
    rw [hw, squaredLength_smul, inv_pow] at he
    have hr : U.radius ^ 2 ≠ 0 := pow_ne_zero _ U.radius_pos.ne'
    have := (inv_mul_eq_div _ _).symm.trans he
    exact (ne_of_lt hz) ((div_eq_iff hr).mp this |>.trans (one_mul _))
  · have hmaps : MapsTo L V U.tube.neighborhood := by
      intro x hx
      obtain ⟨_, _, _, _, hy, _, _, _, _⟩ := hlift x hx
      exact hy
    have hw : ContDiffOn ℝ (⊤ : ℕ∞) w V :=
      (L.contDiff.contDiffOn.sub (hBdiff.comp L.contDiff.contDiffOn hmaps)).const_smul _
    have hsq : ContDiff ℝ (⊤ : ℕ∞) (squaredLength (ι := Fin (d + n))) := by
      unfold squaredLength
      fun_prop
    have ha : ContDiffOn ℝ (⊤ : ℕ∞) a V := contDiffOn_const.sub (hsq.comp_contDiffOn hw)
    apply (ha.prodMk ((ha.smul (hPdiff.comp L.contDiff.contDiffOn hmaps)).prodMk (ha.smul hw))).congr
    intro x hx
    obtain ⟨_, p, _, _, _, hp, hpw, _, hpx⟩ := hlift x hx
    change coordinates (v (toCube x)) = _
    rw [hpx]
    change diskCoordinates p = _
    rw [diskCoordinates, hp, hpw]
    rfl

private theorem scaled_zeroLocus {U : Placement E}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hv : ∀ y, v y ∈ zeroSection n (d + n) ↔ cubePoint U.extent y ∈ E.carrier) :
    zeroLocus v = dilation U.extent⁻¹ '' E.carrier := by
  have hscale (x : Euclidean (d + n)) :
      dilation U.extent⁻¹ (dilation U.extent x) = x := by
    change U.extent⁻¹ • (U.extent • x) = x
    rw [smul_smul, inv_mul_cancel₀ U.extent_pos.ne', one_smul]
  have hscale' (x : Euclidean (d + n)) :
      dilation U.extent (dilation U.extent⁻¹ x) = x := by
    change U.extent • (U.extent⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ U.extent_pos.ne', one_smul]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨cubePoint U.extent y, (hv y).mp hy, ?_⟩
    rw [cubePoint_extent, hscale]
  · rintro ⟨y, hy, rfl⟩
    let p : E.carrier := ⟨y, hy⟩
    let z := normalZero E.manifold Subtype.val p
    have hz : squaredLength z.val.2 ≤ U.radius ^ 2 := by
      simpa [z, normalZero, squaredLength] using sq_nonneg U.radius
    have hx : dilation U.extent (dilation U.extent⁻¹ y) =
        normalAddition E.manifold Subtype.val z := by
      rw [hscale']
      simp [z, p, normalAddition, normalZero]
    have hi (i : Fin (d + n)) : |dilation U.extent⁻¹ y i| < 1 := by
      have hh := U.inside z hz i
      rw [← hx] at hh
      change |U.extent * (dilation U.extent⁻¹ y i)| < U.extent at hh
      rw [abs_mul, abs_of_pos U.extent_pos] at hh
      exact (mul_lt_mul_iff_right₀ U.extent_pos).mp (by simpa only [mul_one] using hh)
    have hc := cubePoint_toCube U.extent (dilation U.extent⁻¹ y) hi
    have hc₁ := cubePoint_toCube 1 (dilation U.extent⁻¹ y) hi
    exact ⟨toCube (dilation U.extent⁻¹ y), (hv _).mpr (by rwa [hc, hscale']), by
      simpa [dilation] using hc₁⟩

private theorem zeroLocus_mem_innerImage {U : Placement E}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hv : ∀ y, v y ∈ zeroSection n (d + n) ↔ cubePoint U.extent y ∈ E.carrier) :
    zeroLocus v ⊆ dilation U.extent ⁻¹' innerImage U := by
  rintro x ⟨y, hy, rfl⟩
  let p : E.carrier := ⟨cubePoint U.extent y, (hv y).mp hy⟩
  refine ⟨normalZero E.manifold Subtype.val p, ?_, ?_⟩
  · simpa [normalZero, squaredLength] using sq_pos_of_pos U.radius_pos
  · rw [← cubePoint_extent]
    simp [normalZero, normalAddition, p]

private theorem gaussLift_derivative_normal {G : GaussMap E}
    {U : Placement E} {A : NormalMap G (d + n)}
    {g : CubicalLoop (d + n) (thomStage n)}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hA : ∀ p, A.classifying p = G.toContinuousMap p ∧
      A.matrix p = (G.toContinuousMap p).val)
    (hg : IsCollapse U A g) (hv : ∀ y, finiteToUniversalThom n (d + n) (v y) = g y)
    {x : Euclidean (d + n)} (p : E.carrier)
    (hx : dilation U.extent x = p.val)
    (hs : DifferentiableAt ℝ (fun y => (coordinateMap v y).2.2) x)
    {w : Euclidean (d + n)} (hw : w ∈ normalFiber E.manifold Subtype.val p) :
    normalDerivative v x w = (U.radius⁻¹ * U.extent) • w := by
  let C : ℝ → Euclidean (d + n) := fun t => x + t • w
  let l (t : ℝ) := t • ((U.radius⁻¹ * U.extent) • w)
  have hc : HasDerivAt C w 0 := by
    simpa [C] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hvc : HasDerivAt ((fun y => (coordinateMap v y).2.2) ∘ C)
      (normalDerivative v x w) 0 := by
    exact hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [C])
  have hl : HasDerivAt l ((U.radius⁻¹ * U.extent) • w) 0 := by
    simpa [l] using (hasDerivAt_id (0 : ℝ)).smul_const ((U.radius⁻¹ * U.extent) • w)
  have hlength : ContDiff ℝ (⊤ : ℕ∞) (squaredLength (ι := Fin (d + n))) := by
    unfold squaredLength
    fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, squaredLength ((U.extent * t) • w) < U.radius ^ 2 :=
    ((hlength.continuous.comp (by fun_prop)).continuousAt.eventually_lt continuousAt_const)
      (by simpa [squaredLength] using sq_pos_of_pos U.radius_pos)
  have hvl : ((fun y => (coordinateMap v y).2.2) ∘ C) =ᶠ[𝓝 0]
      fun t => (1 - squaredLength (l t)) • l t := by
    filter_upwards [hsmall] with t ht
    let z : NormalTotal E.manifold Subtype.val :=
      ⟨(p, (U.extent * t) • w), (normalFiber E.manifold Subtype.val p).smul_mem _ hw⟩
    have hCx : dilation U.extent (C t) = normalAddition E.manifold Subtype.val z := by
      change U.extent • (x + t • w) = p.val + (U.extent * t) • w
      rw [smul_add, smul_smul, ← hx]
      rfl
    obtain ⟨_, disk, _, hvec, hdisk⟩ := gaussLift_disk hA hg hv z ht.le hCx
    have heq : disk.val.val.2 = l t := by
      rw [hvec]
      change U.radius⁻¹ • ((U.extent * t) • w) = t • ((U.radius⁻¹ * U.extent) • w)
      rw [smul_smul, smul_smul]
      congr 1
      ring
    change (coordinates (v (toCube (C t)))).2.2 = _
    rw [hdisk]
    change (diskCoordinates disk).2.2 = _
    simp only [diskCoordinates, heq]
  have hdiff : DifferentiableAt ℝ (fun t => 1 - squaredLength (l t)) 0 :=
    (differentiableAt_const (c := (1 : ℝ))).sub
      ((hlength.contDiffAt.differentiableAt (by decide)).comp 0 hl.differentiableAt)
  have hformula : HasDerivAt (fun t => (1 - squaredLength (l t)) • l t)
      ((U.radius⁻¹ * U.extent) • w) 0 := by
    change HasDerivAt ((fun t => 1 - squaredLength (l t)) • l) _ 0
    simpa [l, squaredLength] using hdiff.hasDerivAt.smul hl
  exact hvc.unique (hformula.congr_of_eventuallyEq hvl)

private theorem tangent_le_ker_of_vanish (F : Embedded d n)
    (W : Euclidean (d + n) → Euclidean (d + n))
    (hW : ∀ x : F.carrier, W x.val = 0) (x : F.carrier)
    {V : Set (Euclidean (d + n))} (hV : IsOpen V) (hxV : x.val ∈ V)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) W V) :
    ambientTangent F.manifold Subtype.val x ≤ (fderiv ℝ W x.val).toLinearMap.ker := by
  obtain ⟨c, hc, hx⟩ := F.manifold.smoothStructure.property.1.1 x
  let e := euclideanChart (d + n)
  let D := chartDerivative c e (Subtype.val : F.carrier → Euclidean (d + n)) x
  have hWchart : ChartContDiffAt ⊤ e e W x.val :=
    ⟨V, hV, hxV, W, hs, Filter.EventuallyEq.rfl⟩
  have hWd : chartDerivative e e W x.val = fderiv ℝ W x.val :=
    coordinateDerivative_eq _ _ _ (mem_univ _) _
      ⟨W, ((hs.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by decide)).hasFDerivAt, Filter.EventuallyEq.rfl⟩
  have hzero : chartDerivative c e (W ∘ Subtype.val : F.carrier → _) x = 0 := by
    apply coordinateDerivative_eq _ _ _ hx
    refine ⟨fun _ => 0, hasFDerivAt_const _ _, Eventually.of_forall ?_⟩
    intro y
    exact (hW y).symm
  have hD : chartDerivative c e (W ∘ Subtype.val : F.carrier → _) x =
      (fderiv ℝ W x.val).comp D := by
    rw [chartDerivative_comp ⊤ le_top c e e Subtype.val W x hx
      continuous_subtype_val.continuousAt ((F.embedding.1 x).2 c hc e F.standard hx (mem_univ _))
      hWchart, hWd]
  change SmoothManifolds.EuclideanTubularData.ambientTangent F.manifold Subtype.val x ≤ _
  rw [SmoothManifolds.EuclideanTubular.ambientTangent_eq_chart F.manifold Subtype.val F.ambient
    F.standard F.embedding.1 x c hc hx]
  rintro _ ⟨w, rfl⟩
  exact DFunLike.congr_fun (hD.symm.trans hzero) w

/-- The derivative in the unit-extent source coordinates is the ambient
normal projection multiplied by the extent-to-radius ratio. -/
private theorem gaussLift_derivative {G : GaussMap E} {U : Placement E}
    {A : NormalMap G (d + n)} {g : CubicalLoop (d + n) (thomStage n)}
    {v : CubicalLoop (d + n) (finiteThomStage n (d + n))}
    (hA : ∀ p, A.classifying p = G.toContinuousMap p ∧
      A.matrix p = (G.toContinuousMap p).val)
    (hg : IsCollapse U A g) (hv : ∀ y, finiteToUniversalThom n (d + n) (v y) = g y)
    {V : Set (Euclidean (d + n))} (hV : IsOpen V)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap v) V)
    (hW : ∀ p : E.carrier, (coordinateMap v (dilation U.extent⁻¹ p.val)).2.2 = 0)
    (p : E.carrier) (hx : dilation U.extent⁻¹ p.val ∈ V) :
    normalDerivative v (dilation U.extent⁻¹ p.val) =
      (U.radius⁻¹ * U.extent) • U.tube.projector p := by
  let J : Euclidean (d + n) →L[ℝ] Euclidean (d + n) := dilation U.extent⁻¹
  let W := fun y => (coordinateMap v y).2.2
  let D := normalDerivative v (J p.val)
  have hdiff := ((hs.contDiffAt (hV.mem_nhds hx)).snd.snd.differentiableAt (by decide))
  have hchain : fderiv ℝ (W ∘ J) p.val = D.comp J :=
    (hdiff.hasFDerivAt.comp p.val J.hasFDerivAt).fderiv
  have ht := tangent_le_ker_of_vanish E (W ∘ J) hW p (hV.preimage J.continuous) hx
    (hs.snd.snd.comp J.contDiff.contDiffOn fun _ hy => hy)
  rw [hchain] at ht
  have hDt (a : Euclidean (d + n)) (ha : a ∈ ambientTangent E.manifold Subtype.val p) :
      D a = 0 := by
    have hz : D (J a) = 0 := ht ha
    change D (U.extent⁻¹ • a) = 0 at hz
    rw [map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero U.extent_pos.ne')
  have hJ : dilation U.extent (J p.val) = p.val := by
    change U.extent • (U.extent⁻¹ • p.val) = p.val
    rw [smul_smul, mul_inv_cancel₀ U.extent_pos.ne', one_smul]
  have hDn (a : Euclidean (d + n)) (ha : a ∈ normalFiber E.manifold Subtype.val p) :
      D a = (U.radius⁻¹ * U.extent) • a :=
    gaussLift_derivative_normal hA hg hv p hJ hdiff ha
  let T := ambientTangent E.manifold Subtype.val p
  let N := normalFiber E.manifold Subtype.val p
  let decomp := T.prodEquivOfIsCompl N (SmoothManifolds.EuclideanTubular.isCompl_dotOrthogonal T)
  ext w : 1
  have hsplit : w = (decomp.symm w).1.val + (decomp.symm w).2.val :=
    (decomp.apply_symm_apply w).symm
  change D w = (U.radius⁻¹ * U.extent) • U.tube.projector p w
  calc
    D w = (U.radius⁻¹ * U.extent) • (decomp.symm w).2.val := by
      conv_lhs => rw [hsplit]
      rw [map_add, hDt _ (decomp.symm w).1.property, hDn _ (decomp.symm w).2.property, zero_add]
    _ = (U.radius⁻¹ * U.extent) • U.tube.projector p w := by
      conv_rhs => rw [hsplit]
      rw [map_add, U.tube.isProjector.2.1 _ _ (decomp.symm w).1.property,
        U.tube.isProjector.2.2.1 _ _ (decomp.symm w).2.property, zero_add]


private theorem smoothCollapseRecovery {f : CubicalLoop (d + n) (thomStage n)}
    (hf : IsEmbeddedCollapse E f) :
    ∃ (g : CubicalLoop (d + n) (thomStage n))
      (v : CubicalLoop (d + n) (finiteThomStage n (d + n)))
      (F : Embedded d n) (V : Set (Euclidean (d + n))),
      GenLoop.Homotopic f g ∧
      (∀ y, finiteToUniversalThom n (d + n) (v y) = g y) ∧
      F.carrier = zeroLocus v ∧ IsRealization F (onePiece E.manifold) ∧
      IsOpen V ∧ zeroLocus v ⊆ V ∧
      (∀ x ∈ V, (∀ i, |x i| < 1) ∧ v (toCube x) ≠ basepoint onSphere) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap v) V ∧
      (∀ x ∈ zeroLocus v, ∃ p : Disk n (Fin (d + n)),
        p.val.val.2 = 0 ∧ v (toCube x) = diskClass onSphere p ∧
        LinearMap.range (normalDerivative v x).toLinearMap = plane p.val.val.1) ∧
      (∀ x : F.carrier,
        ambientTangent F.manifold Subtype.val x = (normalDerivative v x.val).toLinearMap.ker) := by
  obtain ⟨g, G, U, A, hA, hg⟩ := PTCollapse.Closed.gaussCollapseExists E
  have hfg := PTCollapse.Closed.tubeAndNormalIndependence hf ⟨G, U, d + n, A, hg⟩
  obtain ⟨v, hv, hvzero⟩ := collapse_finite_lift hg
  obtain ⟨F, e, hF, _⟩ := dilatedEmbedding E (inv_ne_zero U.extent_pos.ne')
  have hFzero : F.carrier = zeroLocus v := hF.trans (scaled_zeroLocus hvzero).symm
  obtain ⟨hopen, hbasepoint, hdiff⟩ := gaussLift_smooth hA hg hv
  have hsub := zeroLocus_mem_innerImage hvzero
  have hzero (x : F.carrier) : (coordinateMap v x.val).2.2 = 0 := by
    have hx : x.val ∈ zeroLocus v := hFzero ▸ x.property
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨p, hp, hpv⟩ := hy
    change (coordinates (v (toCube x.val))).2.2 = 0
    rw [← hxy, toCube_cubePoint]
    rw [← hpv]
    change (diskCoordinates p).2.2 = 0
    change p.val.val.2 = 0 at hp
    simp [diskCoordinates, hp]
  have hker (x : F.carrier) :
      ambientTangent F.manifold Subtype.val x ≤ (normalDerivative v x.val).toLinearMap.ker :=
    tangent_le_ker_of_vanish F _ hzero x hopen (hsub (hFzero ▸ x.property)) hdiff.snd.snd
  have hpoint (x : F.carrier) : ∃ p : Disk n (Fin (d + n)),
      p.val.val.2 = 0 ∧ v (toCube x.val) = diskClass onSphere p ∧
      LinearMap.range (normalDerivative v x.val).toLinearMap = plane p.val.val.1 ∧
      ambientTangent F.manifold Subtype.val x = (normalDerivative v x.val).toLinearMap.ker := by
    have hxzero : x.val ∈ zeroLocus v := hFzero ▸ x.property
    have hxV := hsub hxzero
    obtain ⟨y, hy, hxy⟩ := hxzero
    let p : E.carrier := ⟨cubePoint U.extent y, (hvzero y).mp hy⟩
    have hp : dilation U.extent x.val = p.val := by rw [← hxy, ← cubePoint_extent]
    let z := normalZero E.manifold Subtype.val p
    have hz : squaredLength z.val.2 ≤ U.radius ^ 2 := by
      simpa [z, normalZero, squaredLength] using sq_nonneg U.radius
    have hxz : dilation U.extent x.val = normalAddition E.manifold Subtype.val z := by
      simpa [z, normalZero, normalAddition] using hp
    obtain ⟨_, disk, hplane, hvec, hvalue⟩ := gaussLift_disk hA hg hv z hz hxz
    have hplane' : plane disk.val.val.1 = normalFiber E.manifold Subtype.val p := by
      rw [hplane]
      exact G.plane_eq p
    let D := (normalDerivative v x.val).toLinearMap
    have hxJ : dilation U.extent⁻¹ p.val = x.val := by
      rw [← hp]
      change U.extent⁻¹ • (U.extent • x.val) = x.val
      rw [smul_smul, inv_mul_cancel₀ U.extent_pos.ne', one_smul]
    have hscaledZero (a : E.carrier) :
        (coordinateMap v (dilation U.extent⁻¹ a.val)).2.2 = 0 :=
      hzero ⟨dilation U.extent⁻¹ a.val, hF.symm ▸ ⟨a.val, a.property, rfl⟩⟩
    have hD := gaussLift_derivative hA hg hv hopen hdiff hscaledZero p (hxJ.symm ▸ hxV)
    rw [hxJ] at hD
    have hRange : D.range = plane disk.val.val.1 := by
      change (normalDerivative v x.val).toLinearMap.range = _
      rw [hD, hplane']
      ext w
      constructor
      · rintro ⟨a, rfl⟩
        exact (normalFiber E.manifold Subtype.val p).smul_mem _
          (U.tube.isProjector.1 p a)
      · intro hw
        let c := U.radius⁻¹ * U.extent
        refine ⟨c⁻¹ • w, ?_⟩
        change c • U.tube.projector p (c⁻¹ • w) = w
        rw [map_smul, U.tube.isProjector.2.2.1 p w hw, smul_smul,
          mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero U.radius_pos.ne') U.extent_pos.ne'), one_smul]
    have hdimPlane : Module.finrank ℝ (plane disk.val.val.1) = n := by
      rw [hplane']
      change Module.finrank ℝ (SmoothManifolds.EuclideanTubularData.normalFiber E.manifold Subtype.val p) = n
      have he := SmoothManifolds.EuclideanTubular.normalFiber_finrank E.manifold Subtype.val
        E.ambient E.standard E.embedding p
      simpa only [Nat.add_sub_cancel_left] using he
    have hdimT : Module.finrank ℝ (ambientTangent F.manifold Subtype.val x) = d :=
      SmoothManifolds.EuclideanTubular.ambientTangent_finrank F.manifold Subtype.val
        F.ambient F.standard F.embedding x
    have hdim := D.finrank_range_add_finrank_ker
    have hdimAmbient : Module.finrank ℝ (Euclidean (d + n)) = d + n := by
      simp [Euclidean]
    have hdim' : Module.finrank ℝ D.range + Module.finrank ℝ D.ker = d + n :=
      hdim.trans hdimAmbient
    rw [hRange, hdimPlane] at hdim'
    have hleKer : Module.finrank ℝ (ambientTangent F.manifold Subtype.val x) ≤
        Module.finrank ℝ D.ker := Submodule.finrank_mono (hker x)
    have hKer : ambientTangent F.manifold Subtype.val x = D.ker :=
      Submodule.eq_of_le_of_finrank_le (hker x) (by omega)
    exact ⟨disk, by simpa [z, normalZero] using hvec, hvalue, hRange, hKer⟩
  refine ⟨g, v, F, _, hfg, hv, hFzero, ⟨onePieceDiffeomorph e⟩,
    hopen, hsub, hbasepoint, hdiff, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hvalue, hRange, _⟩ := hpoint ⟨x, hFzero.symm ▸ hx⟩
    exact ⟨p, hp, hvalue, hRange⟩
  · intro x
    obtain ⟨_, _, _, _, hKer⟩ := hpoint x
    exact hKer

namespace CollapseRecovery

/-- A tubular collapse admits a smooth transverse finite lift whose actual
zero set is diffeomorphic to the original embedded manifold. -/
theorem collapseRecovery : Specs.CollapseRecovery.collapseRecoveryType := by
  intro d n E f hf
  obtain ⟨g, v, F, V, hfg, hv, hF, hreal, hV, hsub, hbase, hdiff, hrange, hker⟩ :=
    smoothCollapseRecovery hf
  let lift : TransverseLift g :=
    { ambientDim := d + n
      loop := v
      lifts := hv
      transverse := ⟨V, hV, hsub, hbase, hdiff, hrange⟩
      preimage := F
      carrier_eq := hF
      tangent_eq := hker }
  exact ⟨g, hfg, lift, hreal⟩

end CollapseRecovery

end

end JointGeometry.PT
