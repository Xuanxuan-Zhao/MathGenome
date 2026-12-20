import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTube
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.IrrationalLine
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.ProductsAndSigns
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.Prod

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Geo0702

open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.ProductData SmoothManifolds.TangentBundleData
open P202.GeodesicData P202.ExponentialData P202.MetricData P202.ConvexNormalData
open P202.Geometry.ConvexNormalNeighborhoods
open Specs.Geo0702.Euler.DiagonalTube Specs.Geo0702.Core.Geodesics
open scoped Topology SmoothManifolds.BoundaryConeData
open SmoothManifolds.OrientationProductData SmoothManifolds.OrientationProducts

universe u

theorem diagonalTube_derivative : DiagonalTubeDerivative.{u} := by
  intro n M _ S g p e he hp
  obtain ⟨K, _, _, hK, _, hgerm⟩ :=
    endpoint_coordinate_differential (leviCivitaConnection g) _
      (riemannianGeodesicFamily_spec g) p e he hp
  exact ⟨K, hK, hgerm⟩

private theorem shear_det {V : Type u} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : (V × V) ≃ₗ[ℝ] (V × V))
    (hL : ∀ v w : V, L (v, w) = (v, v + w)) :
    LinearMap.det L.toLinearMap = 1 := by
  classical
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix (b.prod b)]
  have hm : LinearMap.toMatrix (b.prod b) (b.prod b) L.toLinearMap =
      Matrix.fromBlocks 1 0 1 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, hL,
        Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, Matrix.one_apply,
        Finsupp.single_apply, eq_comm]
  simp [hm]

theorem diagonal_normalOrientation : DiagonalNormalOrientation.{u} := by
  intro n M _ S p
  let V := TangentSpace S p
  let f : (V × V) →ₗ[ℝ] V := LinearMap.snd ℝ V V - LinearMap.fst ℝ V V
  have hk : LinearMap.range (LinearMap.id.prod (LinearMap.id : V →ₗ[ℝ] V)) =
      LinearMap.ker f := by
    ext ⟨v, w⟩
    constructor
    · rintro ⟨x, hx⟩
      change (x, x) = (v, w) at hx
      cases hx
      exact LinearMap.mem_ker.mpr (sub_self _)
    · intro hx
      have heq : w = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      exact ⟨v, by simp [heq]⟩
  have hf : Function.Surjective f := fun v => ⟨(0, v), by simp [f]⟩
  let N := (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)
  let L : (V × V) ≃ₗ[ℝ] (V × V) :=
    { toFun := fun (v, w) => (v, v + w)
      invFun := fun (v, w) => (v, w - v)
      left_inv := by rintro ⟨v, w⟩; simp [add_sub_cancel_left]
      right_inv := by rintro ⟨v, w⟩; simp [sub_eq_add_neg, add_comm v, add_assoc]
      map_add' := by
        rintro ⟨v, w⟩ ⟨x, y⟩
        apply Prod.ext
        · rfl
        · change (v + x) + (w + y) = (v + w) + (x + y)
          abel
      map_smul' := by rintro c ⟨v, w⟩; simp [smul_add] }
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let C := (tangentStructure S).fiberCoordinates.equiv c hc p hp
  have : FiniteDimensional ℝ (TangentSpace S p) :=
    FiniteDimensional.of_injective C.toLinearMap C.injective
  have hdet : LinearMap.det L.toLinearMap = 1 := shear_det L (fun _ _ => rfl)
  refine ⟨N, L, ?_, fun _ _ => rfl, hdet, ?_, ?_⟩
  · intro v w
    change f.quotKerEquivOfSurjective hf (Submodule.Quotient.mk (v, w)) = w - v
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  · let D := (C.prodCongr C).trans (SmoothManifolds.appendCoordinates n n).toLinearEquiv
    let L' := D.symm.trans (L.trans D)
    have hL'det : LinearMap.det L'.toLinearMap = 1 := by
      rw [← LinearEquiv.comp_coe, ← LinearEquiv.comp_coe, LinearMap.comp_assoc, LinearMap.det_conj, hdet]
    intro r
    apply (Module.Ray.map (determinantMap (n+n) D)).injective
    induction r using Module.Ray.ind with
    | h v hv =>
      simp only [Module.Ray.map_apply]
      have he : determinantMap (n+n) D (determinantMap (n+n) L v) =
          determinantMap (n+n) D v := by
        have hcomp : L.trans D = D.trans L' := by
          ext x
          simp [L']
        calc
          _ = determinantMap (n+n) (L.trans D) v := by rw [determinantMap_trans (n+n) L D]; rfl
          _ = determinantMap (n+n) L' (determinantMap (n+n) D v) := by
            rw [hcomp, determinantMap_trans (n+n) D L']; rfl
          _ = _ := by
            change exteriorPower.map (n+n) L'.toLinearMap _ = _
            rw [topExterior_map_eq_smul, hL'det, one_smul]
      congr
  · intro o
    exact ⟨Module.Ray.map (determinantMap n N.symm) (o.val p), by
      rw [determinantMap_symm, ← Module.Ray.map_symm, Equiv.apply_symm_apply]⟩

private theorem positive_lower_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ε, hε, hle⟩ := ih
    refine ⟨min (r i) ε, lt_min (hr i) hε, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

/-- Glue the local inverses after shrinking all fibers by one common radius. -/
private theorem endpoint_tube
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (hc : IsCompact (univ : Set M)) :
    ∃ (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M)),
      let F := riemannianGeodesicFamilyValue g
      0 < ε ∧ h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
      h.source ⊆ exponentialDomain F ∧
      (∀ w, h w = endpointMap S F w) ∧
      h.target = endpointMap S F '' h.source ∧
      ManifoldSmoothOn (phaseManifold S).smoothStructure.val (endpointAtlas S) h h.source ∧
      ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val h.symm h.target := by
  classical
  let F := riemannianGeodesicFamilyValue g
  let f := endpointMap S F
  have localInverse (p : M) := uniform_inverse S g (leviCivitaConnection g) F
    (riemannianGeodesicFamily_spec g) p
  choose r V e hr hV hp hzero hdom he hs hi hball hprod hnorm using localInverse
  obtain ⟨s, hscover⟩ := hc.elim_finite_subcover V hV (fun p _ => mem_iUnion.mpr ⟨p, hp p⟩)
  have cover (p : M) : ∃ i ∈ s, p ∈ V i := by
    simpa only [mem_iUnion, exists_prop] using hscover (mem_univ p)
  obtain ⟨ε, hε, hle⟩ := positive_lower_bound s r hr
  let D : Set (Phase S) := {w | tangentNorm g w.1 w.2 < ε}
  have hD : IsOpen D := isOpen_lt (phaseNorm_continuous g) continuous_const
  let W (i : M) := D ∩ (fun w : Phase S => w.1) ⁻¹' V i
  have hW (i : M) : IsOpen (W i) :=
    hD.inter ((hV i).preimage (continuous_iff_continuousAt.mpr
      fun w => (SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) w).1))
  have hWs {i : M} (his : i ∈ s) : W i ⊆ (e i).source := by
    rintro ⟨p, v⟩ ⟨hv, hp'⟩
    exact hball i p hp' v ((le_of_lt hv).trans (hle i his))
  -- Equal endpoints have the same base, so one local inverse handles both vectors.
  have hInj : InjOn f D := by
    intro a ha b hb hab
    have hbases : a.1 = b.1 := congrArg Prod.fst hab
    obtain ⟨i, his, hai⟩ := cover a.1
    have hae := hWs his (show a ∈ W i from ⟨ha, hai⟩)
    have hbe := hWs his (show b ∈ W i from ⟨hb, show b.1 ∈ V i from hbases ▸ hai⟩)
    exact (e i).injOn hae hbe ((he i hae).trans (hab.trans (he i hbe).symm))
  let inv (z : M × M) := if hz : z ∈ f '' D then hz.choose else ⟨z.1, 0⟩
  have hInv {z : M × M} (hz : z ∈ f '' D) : inv z ∈ D ∧ f (inv z) = z := by
    simpa only [inv, dite_eq_left hz] using hz.choose_spec
  let E : PartialEquiv (Phase S) (M × M) :=
    { toFun := f
      invFun := inv
      source := D
      target := f '' D
      map_source' := fun _ hx => mem_image_of_mem f hx
      map_target' := fun _ hz => (hInv hz).1
      left_inv' := fun _ hx =>
        let hz := mem_image_of_mem f hx
        hInj (hInv hz).1 hx (hInv hz).2
      right_inv' := fun _ hz => (hInv hz).2 }
  have hForward : ManifoldSmoothOn (phaseManifold S).smoothStructure.val
      (endpointAtlas S) f D := by
    intro w hw
    obtain ⟨i, his, hwi⟩ := cover w.1
    have hwW : w ∈ W i := ⟨hw, hwi⟩
    apply SmoothManifolds.manifoldContDiffAt_congr (hs i w (hWs his hwW))
    filter_upwards [(hW i).mem_nhds hwW] with w' hw'
    exact he i (hWs his hw')
  have hopen : IsOpenMap (D.domRestrict f) := by
    intro U hU
    let U' : Set (Phase S) := Subtype.val '' U
    have hU' : IsOpen U' := hD.isOpenMap_subtype_val U hU
    have hEq : D.domRestrict f '' U = ⋃ i : s, e i '' (U' ∩ W i) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, his, hwV⟩ := cover w.val.1
        have hwW : w.val ∈ W i := ⟨w.property, hwV⟩
        exact mem_iUnion.mpr ⟨⟨i, his⟩, w.val, ⟨⟨w, hw, rfl⟩, hwW⟩, he i (hWs his hwW)⟩
      · intro hz
        obtain ⟨i, w, ⟨⟨w', hw', rfl⟩, hwW⟩, rfl⟩ := mem_iUnion.mp hz
        exact ⟨w', hw', (he i (hWs i.property hwW)).symm⟩
    rw [hEq]
    apply isOpen_iUnion
    intro i
    exact ((e i).isOpen_image_iff_of_subset_source
      (fun _ hw => hWs i.property hw.2)).2 (hU'.inter (hW i))
  let h := OpenPartialHomeomorph.ofContinuousOpenRestrict E
    (fun w hw => (hForward w hw).1.continuousWithinAt) hopen hD
  refine ⟨ε, h, hε, rfl, ?_, fun _ => rfl, rfl, hForward, ?_⟩
  · intro w hw
    obtain ⟨i, his, hwi⟩ := cover w.1
    exact hdom i (hWs his (show w ∈ W i from ⟨hw, hwi⟩))
  · intro z hz
    have hz' := hInv hz
    obtain ⟨i, his, hwi⟩ := cover (inv z).1
    have hwW : inv z ∈ W i := ⟨hz'.1, hwi⟩
    have hes : inv z ∈ (e i).source := hWs his hwW
    have hez : e i (inv z) = z := (he i hes).trans hz'.2
    have hzi : z ∈ e i '' W i := ⟨inv z, hwW, hez⟩
    have hOi : IsOpen (e i '' W i) :=
      ((e i).isOpen_image_iff_of_subset_source (hWs his)).2 (hW i)
    apply SmoothManifolds.manifoldContDiffAt_congr (hi i z (hez ▸ (e i).map_source hes))
    filter_upwards [hOi.mem_nhds hzi] with z' hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hwe := hWs his hw
    have hfz : f w = e i w := (he i hwe).symm
    have hzw : e i w ∈ f '' D := ⟨w, hw.1, hfz⟩
    exact ((e i).left_inv hwe).trans (hInj (hInv hzw).1 hw.1
      ((hInv hzw).2.trans hfz.symm)).symm

section Time

open SmoothManifolds.IrrationalLineData

private theorem timeAtlas_smooth {k : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart k .euclidean X)} (hA : IsContDiffAtlas (⊤ : ℕ∞) A) :
    IsContDiffAtlas (⊤ : ℕ∞) (timeAtlas A) :=
  SmoothManifolds.productAtlas_isContDiffAtlas _ _ _ _
    SmoothManifolds.IrrationalLine.realAtlas_smooth hA

private theorem timeLift_smoothAt {k l : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (ModelChart k .euclidean X)} {B : Set (ModelChart l .euclidean Y)}
    {f : X → Y} {z : ℝ × X} (hf : ManifoldSmoothAt A B f z.2) :
    ManifoldSmoothAt (timeAtlas A) (timeAtlas B) (fun w => (w.1, f w.2)) z := by
  refine ⟨continuousAt_fst.prodMk (hf.1.comp continuousAt_snd), ?_⟩
  rintro _ ⟨r, hr, c, hc, rfl⟩ _ ⟨r', hr', d, hd, rfl⟩ hz hz'
  have hzc : z.2 ∈ c.source := by
    rw [SmoothManifolds.productChart_source] at hz
    exact hz.2
  have hzd : f z.2 ∈ d.source := by
    rw [SmoothManifolds.productChart_source] at hz'
    exact hz'.2
  obtain ⟨U, hU, hzu, G, hG, heq⟩ := hf.2 c hc d hd hzc hzd
  let C := SmoothManifolds.appendCoordinates 1 k
  let D := SmoothManifolds.appendCoordinates 1 l
  have hG' : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => D ((C.symm x).1, G (C.symm x).2))
      ((fun x => (C.symm x).2) ⁻¹' U) :=
    D.contDiff.contDiffOn.comp
      ((contDiff_fst.comp C.symm.contDiff).contDiffOn.prodMk
        (hG.comp (contDiff_snd.comp C.symm.contDiff).contDiffOn (fun _ hx => hx)))
      (fun _ _ => mem_univ _)
  refine ⟨_, hU.preimage (continuous_snd.comp C.symm.continuous), ?_, _, hG', ?_⟩
  · change (C.symm (C ((r z.1).val, (c z.2).val))).2 ∈ U
    rw [C.symm_apply_apply]
    exact hzu
  have hrr : r = r' := (mem_singleton_iff.mp hr).trans (mem_singleton_iff.mp hr').symm
  cases hrr
  filter_upwards [continuousAt_snd.eventually heq] with w hw
  simp only [SmoothManifolds.productChart_val, C, D,
    ContinuousLinearEquiv.symm_apply_apply, hw]

private theorem zeroTime_smoothAt {k : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart k .euclidean X)} (hA : IsContDiffAtlas (⊤ : ℕ∞) A) (x : X) :
    ManifoldSmoothAt A (timeAtlas A) (fun y => ((0 : ℝ), y)) x := by
  obtain ⟨c, hc, hxc⟩ := hA.1 x
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _ hA (timeAtlas_smooth hA)
    (fun y : X => ((0 : ℝ), y)) x).2
  let C : ProductCoordinates 1 .euclidean k .euclidean .euclidean :=
    ⟨SmoothManifolds.appendCoordinates 1 k, by simp [modelSet]⟩
  refine ⟨continuousAt_const.prodMk continuousAt_id, c, hc, productChart C realChart c,
    ⟨realChart, rfl, c, hc, rfl⟩, hxc, ?_, ?_⟩
  · rw [SmoothManifolds.productChart_source]
    exact ⟨mem_univ _, hxc⟩
  · refine ⟨univ, isOpen_univ, mem_univ _,
      fun v => C.linearEquiv ((realChart 0).val, v), ?_, Eventually.of_forall (fun _ => rfl)⟩
    exact (C.linearEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn

/-- In bundle coordinates, real scaling multiplies only the vertical block. -/
private theorem scale_smoothAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (z : ℝ × Phase S) :
    ManifoldSmoothAt (timeAtlas (phaseManifold S).smoothStructure.val)
      (phaseManifold S).smoothStructure.val (fun w => scale w.1 w.2) z := by
  let B := tangentStructure S
  let A := B.productCoordinates.linearEquiv
  let C : ProductCoordinates 1 .euclidean (n + n) .euclidean .euclidean :=
    ⟨SmoothManifolds.appendCoordinates 1 (n + n), by simp [modelSet]⟩
  obtain ⟨c, hc, hzc⟩ := S.smoothStructure.property.1.1 z.2.1
  let b := B.chart c hc
  have hb := SmoothManifolds.TangentBundle.chart_mem S B c hc
  have hzb : z.2 ∈ b.source := by
    simpa only [b, B.chart_source, mem_preimage, projection] using hzc
  have hscale : ∀ w : ℝ × Phase S, w.2 ∈ b.source → scale w.1 w.2 ∈ b.source := by
    intro w hw
    simpa only [b, B.chart_source, mem_preimage, projection, scale] using hw
  let K : ℝ × Euclidean (n + n) → Euclidean (n + n) :=
    fun w => A ((A.symm w.2).1, w.1 • (A.symm w.2).2)
  have hK : ContDiff ℝ (⊤ : ℕ∞) K :=
    A.contDiff.comp ((contDiff_fst.comp (A.symm.contDiff.comp contDiff_snd)).prodMk
      (contDiff_fst.smul (contDiff_snd.comp (A.symm.contDiff.comp contDiff_snd))))
  have hcoord (w : ℝ × Phase S) (hw : w.2 ∈ b.source) :
      (b (scale w.1 w.2)).val = K (w.1, (b w.2).val) := by
    have hwc : w.2.1 ∈ c.source := by
      simpa only [b, B.chart_source, mem_preimage, projection] using hw
    change ((B.chart c hc) ⟨w.2.1, w.1 • w.2.2⟩).val = _
    rw [B.chart_apply c hc ⟨w.2.1, w.1 • w.2.2⟩ hwc]
    dsimp only [K, b]
    rw [B.chart_apply c hc w.2 hwc]
    change A ((c w.2.1).val, (B.fiberCoordinates.equiv c hc w.2.1 hwc) (w.1 • w.2.2)) =
      A ((A.symm (A ((c w.2.1).val, (B.fiberCoordinates.equiv c hc w.2.1 hwc) w.2.2))).1,
        w.1 • (A.symm (A ((c w.2.1).val, (B.fiberCoordinates.equiv c hc w.2.1 hwc) w.2.2))).2)
    rw [A.symm_apply_apply, map_smul]
  let G : ℝ × Phase S → ModelSpace (n + n) .euclidean :=
    fun w => ⟨K (w.1, (b w.2).val), mem_univ _⟩
  have hG : ContinuousAt G z := by
    apply tendsto_subtype_rng.mpr
    exact hK.continuous.continuousAt.comp (continuousAt_fst.prodMk
      (continuous_subtype_val.continuousAt.comp ((b.continuousAt hzb).comp continuousAt_snd)))
  have hG_eq : ∀ w : ℝ × Phase S, w.2 ∈ b.source → G w = b (scale w.1 w.2) :=
    fun w hw => Subtype.ext (hcoord w hw).symm
  have hcont : ContinuousAt (fun w : ℝ × Phase S => scale w.1 w.2) z := by
    have ht : G z ∈ b.target := by rw [hG_eq z hzb]; exact b.map_source (hscale z hzb)
    apply ((b.symm.continuousAt ht).comp hG).congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds (b.open_source.mem_nhds hzb)] with w hw
    change b.symm (G w) = _
    rw [hG_eq w hw, b.left_inv (hscale w hw)]
  let hB := (phaseManifold S).smoothStructure.property.1
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _ (timeAtlas_smooth hB) hB
    (fun w => scale w.1 w.2) z).2
  refine ⟨hcont, productChart C realChart b, ⟨realChart, rfl, b, hb, rfl⟩, b, hb, ?_,
    hscale z hzb, ?_⟩
  · rw [SmoothManifolds.productChart_source]
    exact ⟨mem_univ _, hzb⟩
  · let E : Euclidean (1 + (n + n)) → Euclidean (n + n) :=
      fun x => K ((C.linearEquiv.symm x).1 0, (C.linearEquiv.symm x).2)
    have hE : ContDiff ℝ (⊤ : ℕ∞) E :=
      hK.comp (((contDiff_pi.mp contDiff_id) 0).comp
        (contDiff_fst.comp C.linearEquiv.symm.contDiff) |>.prodMk
          (contDiff_snd.comp C.linearEquiv.symm.contDiff))
    refine ⟨univ, isOpen_univ, mem_univ _, E, hE.contDiffOn, ?_⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds (b.open_source.mem_nhds hzb)] with w hw
    simpa only [E, SmoothManifolds.productChart_val, ContinuousLinearEquiv.symm_apply_apply]
      using (show K (((realChart w.1).val) 0, (b w.2).val) = _ from (hcoord w hw).symm)

end Time

theorem diagonalTube_exists : DiagonalTubeExists.{u} := by
  intro n M _ S g hclosed
  let F := riemannianGeodesicFamilyValue g
  let A := endpointAtlas S
  let B := (phaseManifold S).smoothStructure.val
  obtain ⟨ε, h, hε, hD, hdom, hh, htarget, hforward, hinverse⟩ := endpoint_tube g hclosed.1
  have hEq : EqOn h (endpointMap S F) h.source := fun _ _ => hh _
  have hzero_mem (p : M) : (⟨p, 0⟩ : Phase S) ∈ h.source := by
    rw [hD]
    change tangentNorm g p 0 < ε
    simpa only [P202.Geometry.SmoothMetrics.tangentNorm_zero] using hε
  have hzero (p : M) : h ⟨p, 0⟩ = (p, p) :=
    (hh _).trans (endpointMap_zero (leviCivitaConnection g) F (riemannianGeodesicFamily_spec g) p)
  have hdiag (p : M) : (p, p) ∈ h.target := hzero p ▸ h.map_source (hzero_mem p)
  have hlog (p : M) : h.symm (p, p) = ⟨p, 0⟩ := by
    rw [← hzero, h.left_inv (hzero_mem p)]
  have hScale {w : Phase S} (hw : w ∈ h.source) {t : ℝ} (ht : t ∈ Icc 0 1) :
      scale t w ∈ h.source := by
    rw [hD] at hw ⊢
    change P202.MetricData.tangentNorm g w.1 (t • w.2) < ε
    rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (P202.Geometry.SmoothMetrics.tangentNorm_nonneg g w.1 w.2)
      ht.2).trans_lt hw
  let H : ℝ × (M × M) → M × M := fun z => h (scale z.1 (h.symm z.2))
  let R : M × M → M × M := fun z => (z.1, z.1)
  have hAtZero (z : M × M) (hz : z ∈ h.target) : H (0, z) = R z := by
    change h ⟨(h.symm z).1, (0 : ℝ) • (h.symm z).2⟩ = R z
    rw [zero_smul, hzero, inverse_base F h hEq hz]
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A :=
    SmoothManifolds.productAtlas_isContDiffAtlas _ _ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1
  have hB : IsContDiffAtlas (⊤ : ℕ∞) B := (phaseManifold S).smoothStructure.property.1
  have hH : ManifoldSmoothOn (timeAtlas A) A H (Icc 0 1 ×ˢ h.target) := by
    intro z hz
    exact SmoothManifolds.manifoldContDiffAt_comp hB.1
      (SmoothManifolds.manifoldContDiffAt_comp (timeAtlas_smooth hB).1
        (timeLift_smoothAt (hinverse z.2 hz.2)) (scale_smoothAt S (z.1, h.symm z.2)))
      (hforward _ (hScale (h.map_target hz.2) hz.1))
  refine ⟨ε, h, hε, hD, hdom, hEq, htarget, fun p => ⟨hzero p, hdiag p⟩, hforward, hinverse,
    ?_, hH, ?_, ?_, ?_⟩
  · intro z hz
    apply SmoothManifolds.manifoldContDiffAt_congr
      (SmoothManifolds.manifoldContDiffAt_comp (timeAtlas_smooth hA).1 (zeroTime_smoothAt hA z)
        (hH (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩))
    filter_upwards [h.open_target.mem_nhds hz] with z' hz'
    exact hAtZero z' hz'
  · exact fun z hz => h.map_source (hScale (h.map_target hz.2) hz.1)
  · intro z hz
    refine ⟨hAtZero z hz, ?_⟩
    change h ⟨(h.symm z).1, (1 : ℝ) • (h.symm z).2⟩ = z
    rw [one_smul, Sigma.eta, h.right_inv hz]
  · intro p t
    change h (scale t (h.symm (p, p))) = (p, p)
    rw [hlog]
    change h (⟨p, t • (0 : TangentSpace S p)⟩ : Phase S) = (p, p)
    rw [smul_zero, hzero]

end Geo0702
