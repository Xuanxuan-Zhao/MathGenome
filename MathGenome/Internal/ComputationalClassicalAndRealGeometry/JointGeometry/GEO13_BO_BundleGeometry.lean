import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO_BundleGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags
import Mathlib.Tactic.FinCases
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace JointGeometry.BO.BundleGeometry

open CategoryTheory Opposite
open scoped Matrix
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.RPInfinite.Specs (space stage)
open P202Specs.CupProduct (H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing (cupPower_one)
open JointGeometry.BO.Specs (TautologicalModel UniversalModel IsProjectiveGenerator
  HasLineNormalization degreeOneNormalizationType)
open scoped JointGeometry.BO.Specs

/-- Each power of the normalized generator spans its homogeneous component. -/
theorem projectivePowerBasis (u : H F₂ space 1)
    (hu : IsProjectiveGenerator u) (n : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton F₂ (H F₂ space n)
      (cupPower (naturalRing.ring space) u n)) := by
  let r := hPullback F₂ (stage n) n
  have hr : Function.Bijective r := RPInfinite.skeletalComparison.2.2 n n le_rfl
  have h := hu.2 n n le_rfl
  change Function.Bijective (fun c : F₂ => c • r (cupPower (naturalRing.ring space) u n)) at h
  have hc : (r ∘ LinearMap.toSpanSingleton F₂ (H F₂ space n)
      (cupPower (naturalRing.ring space) u n)) =
      fun c : F₂ => c • r (cupPower (naturalRing.ring space) u n) := by
    funext c
    exact r.map_smul c _
  rw [← hc] at h
  exact ⟨fun a b hab => h.injective (congrArg r hab), fun y => by
    obtain ⟨c, hc⟩ := h.surjective (r y)
    exact ⟨c, hr.injective hc⟩⟩

theorem degreeOneNormalization : degreeOneNormalizationType := by
  intro u a hu ha
  obtain ⟨r, hr⟩ := (projectivePowerBasis u hu 1).surjective a
  change r • cupPower (naturalRing.ring space) u 1 = a at hr
  rw [cupPower_one] at hr
  fin_cases r
  · have hzero : a = 0 := hr.symm.trans (zero_smul F₂ u)
    exact (ha (hzero ▸ map_zero _)).elim
  · exact hr.symm.trans (one_smul F₂ u)

open UniversalBundle (BO)
open JointGeometry.RPInfinite.Specs (Projective)

section LineNormalization

open JointGeometry.RPInfinite.Specs (Sphere sphereStage antipode projection coordinates
  continuous_sphereStage)
open P202Specs.SpheresDisks (sphere)
open P202Specs.RealProjectiveHomology (projective quotientMap antipodal)
open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle w1)
open _root_.Specs.Geo0702.Spin.Lines (Sign signBit)
open scoped unitInterval

/-- On the first finite skeleton the antipodal cover has nontrivial monodromy. -/
private theorem lineCover_stage_nonzero {P : Type} [TopologicalSpace P]
    (e : Projective ≃ₜ BO 1) (B : SignBundle (BO 1) P) (F : C(Sphere, P))
    (hF : ∀ x, B.proj (F x) = e (projection x))
    (hsign : ∀ x, F (antipode x) = B.action.act (F x) ⟨-1⟩) :
    hPullback F₂ (stage 1) 1 (hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (w1 B)) ≠ 0 := by
  let f : C(projective 1, BO 1) := (⟨e, e.continuous⟩ : C(Projective, BO 1)).comp (stage 1).hom
  let A := _root_.Specs.Geo0702.Core.Principal.pullback B f f.continuous
  let G : C(_root_.Specs.Geo0702.Core.Principal.PullbackTotal B f, P) :=
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hA : w1 A = hPullback F₂ (TopCat.ofHom f) 1 (w1 B) :=
    Geo0702.Spin.OrientationClass.natural f B A G (fun z => z.property.symm) (fun _ _ => rfl)
  let := P202.SpheresDisks.sphere_pathConnected 0
  let v : sphere 1 := Classical.arbitrary _
  let α : Path v (antipodal 1 v) := Classical.choice (PathConnectedSpace.joined v (antipodal 1 v))
  let l : C(unitInterval, projective 1) := (quotientMap 1).hom.comp α.toContinuousMap
  have hl : l 0 = l 1 := by
    change quotientMap 1 (α 0) = quotientMap 1 (α 1)
    rw [α.source, α.target]
    exact Quotient.sound (Or.inr (neg_neg v.val).symm)
  let β : C(unitInterval, P) :=
    F.comp ((⟨sphereStage 1, continuous_sphereStage 1⟩ : C(sphere 1, Sphere)).comp α.toContinuousMap)
  have hβ (t) : f (l t) = B.proj (β t) := (hF (sphereStage 1 (α t))).symm
  let L : C(unitInterval, _root_.Specs.Geo0702.Core.Principal.PullbackTotal B f) :=
    ⟨fun t => ⟨(l t, β t), hβ t⟩, (l.continuous.prodMk β.continuous).subtype_mk _⟩
  have hv : sphereStage 1 (antipodal 1 v) = antipode (sphereStage 1 v) := by
    apply Subtype.ext
    funext j
    by_cases hj : j < 2 <;> simp [sphereStage, coordinates, antipodal, antipode, hj]
  have hL : L 1 = A.action.act (L 0) ⟨-1⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact hl.symm
    · change F (sphereStage 1 (α 1)) = B.action.act (F (sphereStage 1 (α 0))) ⟨-1⟩
      rw [α.source, α.target, hv, hsign]
  obtain ⟨z, _, hz⟩ :=
    Geo0702.Spin.OrientationClass.loopEvaluation A l hl L rfl ⟨-1⟩ hL
  have hnon : w1 A ≠ 0 := by
    intro h
    rw [h] at hz
    have hneg : signBit (-1 : Sign) = 1 := by
      unfold signBit
      norm_num
    rw [hneg] at hz
    rw [map_zero, LinearMap.zero_apply] at hz
    exact zero_ne_one hz
  have hcomp : hPullback F₂ (TopCat.ofHom f) 1 (w1 B) =
      hPullback F₂ (stage 1) 1
        (hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (w1 B)) := by
    change hPullback F₂ (stage 1 ≫ TopCat.ofHom ⟨e, e.continuous⟩) 1 (w1 B) = _
    simp only [hPullback, op_comp, Functor.map_comp, ModuleCat.hom_comp]
    rfl
  exact fun hh => hnon (hA.trans (hcomp.trans hh))

open JointGeometry.Flags.Specs (lineAtlasOfMetric)
open JointGeometry.ThomIso.Specs (FiberNorm)
open JointGeometry.EulerBundle.Specs (UnitVectors IsUnitCover)

/-- Euler normalization reduces the universal degree-one comparison to
the geometric identification of the actual unit-frame cover. -/
private theorem lineNormalization_of_unitCover (B : UniversalModel 0)
    (e : Projective ≃ₜ BO 1) (u : H F₂ space 1) (hu : IsProjectiveGenerator u)
    (m : FiberNorm (lineAtlasOfMetric B.bundle))
    (P : SignBundle (BO 1) (UnitVectors (lineAtlasOfMetric B.bundle) m))
    (F : Sphere ≃ₜ UnitVectors (lineAtlasOfMetric B.bundle) m)
    (hm : ∀ p, m.length p ^ 2 = B.bundle.metric p.proj p.2 p.2)
    (hP : IsUnitCover (lineAtlasOfMetric B.bundle) m P)
    (hF : ∀ x, P.proj (F x) = e (projection x))
    (hv : ∀ x, B.vector (F x).val.proj (F x).val.2 = x.val)
    (hsign : ∀ x, F (antipode x) = P.action.act (F x) ⟨-1⟩) :
    HasLineNormalization B e u := by
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (lineAtlasOfMetric B.bundle)
  have hw := JointGeometry.Flags.whitneyLine B.bundle t ht
  have he := JointGeometry.EulerBundle.realLineEuler (lineAtlasOfMetric B.bundle) m P hP t ht
  have hnon := lineCover_stage_nonzero e P ⟨F, F.continuous⟩ hF hsign
  rw [← he, ← hw] at hnon
  exact ⟨m, P, F, t, hm, hP, hF, hv, hsign, ht, hw, he,
    hnon, degreeOneNormalization u _ hu hnon⟩

end LineNormalization

section TautologicalCoordinates

open Bundle UniversalBundle UniversalClassifying
open SmoothManifolds.ModelData (Euclidean)
open Topology

open private evalFrame evalFrame_action evalFrame_injective_fiber isQuotientMap_evalFrame
  projection_evalFrame linear_evalFrame from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

/-- Fiber coordinates obtained by choosing one orthonormal frame above each
base point. The topology on these coordinates is induced from the universal
pullback, so the choice need not be continuous. -/
private def framePullbackEquiv {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x) :
    TotalSpace (Euclidean (m + 1)) (fun _ : X => Fin (m + 1) → ℝ) ≃ UniversalPullback f := by
  let g : TotalSpace (Euclidean (m + 1)) (fun _ : X => Fin (m + 1) → ℝ) → UniversalPullback f :=
    fun p => ⟨(p.proj, evalFrame (A p.proj, p.snd)), (projection_evalFrame _).trans (hA _)⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨x, v⟩ ⟨y, w⟩ h
    have hxy : x = y := congrArg (fun p : UniversalPullback f => p.val.1) h
    subst y
    have hv : evalFrame (A x, v) = evalFrame (A x, w) :=
      congrArg (fun p : UniversalPullback f => p.val.2) h
    rw [evalFrame_injective_fiber (A x) hv]
  · rintro ⟨⟨x, v⟩, hv⟩
    obtain ⟨⟨B, w⟩, hw⟩ := (isQuotientMap_evalFrame (m + 1)).surjective v
    have hp : span (m + 1) (A x) = span (m + 1) B := by
      rw [hA, ← hv, ← hw, projection_evalFrame]
    obtain ⟨s, hs, _⟩ := existsUnique_frameAction (A x) B hp
    refine ⟨⟨x, s.val *ᵥ w⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    change evalFrame (A x, s.val *ᵥ w) = v
    rw [← evalFrame_action, hs]
    exact hw

private theorem frameCoordinates_metric {n : ℕ} (A : Frames n) (v w : Fin n → ℝ) :
    (∑' j : ℕ, universalVector n (evalFrame (A, v)) j *
      universalVector n (evalFrame (A, w)) j) = v ⬝ᵥ w := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change (∑' j : ℕ, (if hj : j < N then (A.val *ᵥ v) ⟨j, hj⟩ else 0) *
      (if hj : j < N then (A.val *ᵥ w) ⟨j, hj⟩ else 0)) = _
    rw [tsum_eq_sum (s := Finset.univ.map Fin.valEmbedding) (fun j hj => by
      have hn : ¬ j < N := fun h => hj (Finset.mem_map.mpr ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
      simp [hn]), Finset.sum_map]
    simp only [Fin.valEmbedding_apply, Fin.is_lt, dite_true]
    change (A.val *ᵥ v) ⬝ᵥ (A.val *ᵥ w) = v ⬝ᵥ w
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      A.property, Matrix.vecMul_one]

open Set Function
open private frameChart isOpen_frameChart frameSection span_frameSection
  frameSectionCoordinate act_frameSectionCoordinate chartVector_evalFrame
  pullbackChart chartVector finiteSpan_surjective mem_frameChart_finiteSpan
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)

private def trivializationFromOpenCoordinates
    {X Z V : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace V]
    [Inhabited V] (proj : Z → X) (hproj : Continuous proj) (U : Set X) (hU : IsOpen U)
    (e : (proj ⁻¹' U : Set Z) ≃ₜ U × V)
    (he : ∀ z, (e z).1.val = proj z.val) (zero : X → Z) :
    Trivialization V proj := by
  classical
  let c : Z → X × V := fun z => if h : proj z ∈ U then
    ((e ⟨z, h⟩).1.val, (e ⟨z, h⟩).2) else (proj z, default)
  let d : X × V → Z := fun p =>
    if h : p.1 ∈ U then (e.symm (⟨p.1, h⟩, p.2)).val else zero p.1
  have hc (z : Z) (hz : proj z ∈ U) : c z = ((e ⟨z, hz⟩).1.val, (e ⟨z, hz⟩).2) :=
    dite_eq_left hz
  have hd (p : X × V) (hp : p.1 ∈ U) : d p = (e.symm (⟨p.1, hp⟩, p.2)).val :=
    dite_eq_left hp
  have hprojd (p : X × V) (hp : p.1 ∈ U) : proj (d p) = p.1 := by
    rw [hd]
    simpa only [e.apply_symm_apply] using (he (e.symm (⟨p.1, hp⟩, p.2))).symm
  refine { toFun := c, invFun := d, source := proj ⁻¹' U, target := U ×ˢ univ
           baseSet := U, open_baseSet := hU, source_eq := rfl, target_eq := rfl
           open_source := hU.preimage hproj, open_target := hU.prod isOpen_univ
           map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_
           continuousOn_toFun := ?_, continuousOn_invFun := ?_, proj_toFun := ?_ }
  · intro z hz
    rw [hc z hz]
    exact ⟨(e ⟨z, hz⟩).1.property, mem_univ _⟩
  · intro p hp
    change proj (d p) ∈ U
    rw [hprojd p hp.1]
    exact hp.1
  · intro z hz
    have hcz : (c z).1 ∈ U := by rw [hc z hz]; exact (e ⟨z, hz⟩).1.property
    rw [hd _ hcz]
    have hpair : ((⟨(c z).1, hcz⟩ : U), (c z).2) = e ⟨z, hz⟩ := by
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst (hc z hz))
      · exact congrArg (fun p : X × V => p.2) (hc z hz)
    rw [hpair, e.symm_apply_apply]
  · intro p hp
    have hdp : proj (d p) ∈ U := by rw [hprojd p hp.1]; exact hp.1
    have hsub : (⟨d p, hdp⟩ : (proj ⁻¹' U : Set Z)) =
      e.symm (⟨p.1, hp.1⟩, p.2) := Subtype.ext (hd p hp.1)
    rw [hc _ hdp, hsub, e.apply_symm_apply]
  · apply continuousOn_iff_continuous_domRestrict.2
    exact ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      |>.comp e.continuous).congr (fun z => (hc z.val z.property).symm)
  · apply continuousOn_iff_continuous_domRestrict.2
    exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun p : (U ×ˢ (univ : Set V) : Set (X × V)) => p.property.1)).prodMk
        (continuous_snd.comp continuous_subtype_val)))).congr (fun p => (hd p.val p.property.1).symm)
  · intro z hz
    change (c z).1 = proj z
    rw [hc z hz]
    exact he ⟨z, hz⟩

@[instance_reducible] private def frameModelTopology {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x) :
    TopologicalSpace (TotalSpace (Euclidean (m + 1)) (fun _ : X => Fin (m + 1) → ℝ)) :=
  TopologicalSpace.induced (framePullbackEquiv f A hA) inferInstance

private def frameModelHomeomorph {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x) :
    letI := frameModelTopology f A hA
    TotalSpace (Euclidean (m + 1)) (fun _ : X => Fin (m + 1) → ℝ) ≃ₜ UniversalPullback f := by
  letI := frameModelTopology f A hA
  exact (framePullbackEquiv f A hA).toHomeomorphOfIsInducing ⟨rfl⟩

private def restrictPullback {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(X, BO n)) (U : Set X) :
    {p : UniversalPullback f // p.val.1 ∈ U} ≃ₜ
      UniversalPullback (f.comp ⟨Subtype.val, continuous_subtype_val (p := (· ∈ U))⟩) where
  toFun p := ⟨(⟨p.val.val.1, p.property⟩, p.val.val.2), p.val.property⟩
  invFun p := ⟨⟨(p.val.1.val, p.val.2), p.property⟩, p.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have c : Continuous (fun p : {p : UniversalPullback f // p.val.1 ∈ U} => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_fst.comp c).subtype_mk _).prodMk
      (continuous_snd.comp c)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

private def frameChartCoordinates {X : Type} [TopologicalSpace X] {m N : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x)
    (Q : FiniteFrames (m + 1) N) :
    letI := frameModelTopology f A hA
    {p : TotalSpace (Euclidean (m + 1)) (fun _ : X => Fin (m + 1) → ℝ) //
      f p.proj ∈ frameChart Q} ≃ₜ (f ⁻¹' frameChart Q : Set X) × Euclidean (m + 1) := by
  letI := frameModelTopology f A hA
  let U := f ⁻¹' frameChart Q
  let fU : C(U, BO (m + 1)) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  exact ((frameModelHomeomorph f A hA).subtype (p := fun p => f p.proj ∈ frameChart Q)
    (q := fun p => p.val.1 ∈ U) (fun _ => Iff.rfl)).trans
      ((restrictPullback f U).trans (pullbackChart Q fU (fun x => x.property)))

private def frameModelTrivialization {X : Type} [TopologicalSpace X] {m N : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x)
    (Q : FiniteFrames (m + 1) N) :
    letI := frameModelTopology f A hA
    Trivialization (Euclidean (m + 1))
      (TotalSpace.proj (F := Euclidean (m + 1)) (E := fun _ : X => Fin (m + 1) → ℝ)) := by
  letI := frameModelTopology f A hA
  have hp : Continuous (TotalSpace.proj (F := Euclidean (m + 1))
      (E := fun _ : X => Fin (m + 1) → ℝ)) :=
    continuous_fst.comp (continuous_subtype_val.comp (frameModelHomeomorph f A hA).continuous)
  exact trivializationFromOpenCoordinates _ hp _ ((isOpen_frameChart Q).preimage f.continuous)
    (frameChartCoordinates f A hA Q) (fun _ => rfl) (fun x => ⟨x, 0⟩)

private theorem frameModelTrivialization_apply {X : Type} [TopologicalSpace X] {m N : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x)
    (Q : FiniteFrames (m + 1) N) (x : X) (hx : f x ∈ frameChart Q) (v : Fin (m + 1) → ℝ) :
    letI := frameModelTopology f A hA
    (frameModelTrivialization f A hA Q ⟨x, v⟩).2 =
      (frameSectionCoordinate Q (A x)).val *ᵥ v := by
  classical
  change ((if h : f x ∈ frameChart Q then
    (((frameChartCoordinates f A hA Q) ⟨⟨x, v⟩, h⟩).1.val,
      ((frameChartCoordinates f A hA Q) ⟨⟨x, v⟩, h⟩).2) else
    (x, default)) : X × Euclidean (m + 1)).2 = _
  rw [dite_eq_left hx]
  change chartVector Q ⟨evalFrame (A x, v), _⟩ = _
  exact chartVector_evalFrame Q (A x, v) _

private theorem frameModelTrivialization_metric {X : Type} [TopologicalSpace X] {m N : ℕ}
    (f : C(X, BO (m + 1))) (A : X → Frames (m + 1)) (hA : ∀ x, span (m + 1) (A x) = f x)
    (Q : FiniteFrames (m + 1) N) (x : X) (hx : f x ∈ frameChart Q)
    (v w : Euclidean (m + 1)) :
    letI := frameModelTopology f A hA
    (frameModelTrivialization f A hA Q).symm x v ⬝ᵥ
      (frameModelTrivialization f A hA Q).symm x w = v ⬝ᵥ w := by
  let := frameModelTopology f A hA
  let c := frameModelTrivialization f A hA Q
  have h (y : Euclidean (m + 1)) :
      evalFrame (A x, c.symm x y) =
        evalFrame (frameSection Q (f x), y) := by
    have hxc : x ∈ c.baseSet := hx
    have hh := congrArg Prod.snd (c.apply_symm_apply' (x := y) hxc)
    rw [← c.mk_symm hxc y] at hh
    change (c ⟨x, c.symm x y⟩).2 = y at hh
    rw [frameModelTrivialization_apply f A hA Q x hx] at hh
    have he : (frameSectionCoordinate Q (A x)).val *ᵥ c.symm x y = y := hh
    have hbase : span (m + 1) (A x) ∈ frameChart Q := by rw [hA x]; exact hx
    have hg := act_frameSectionCoordinate Q (A x) hbase
    rw [hA x] at hg
    calc
      _ = evalFrame (act (frameSection Q (f x)) (frameSectionCoordinate Q (A x)), c.symm x y) :=
        congrArg (fun z => evalFrame (z, c.symm x y)) hg.symm
      _ = _ := by rw [evalFrame_action, he]
  rw [← frameCoordinates_metric (A x), h v, h w, frameCoordinates_metric]

/-- The actual tautological pullback admits its Euclidean metric and linear charts. -/
def tautologicalModel {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X, BO (m + 1))) : TautologicalModel f := by
  let A (x : X) := ((principalFrameBundle (m + 1)).1.surjective (f x)).choose
  have hA (x : X) : span (m + 1) (A x) = f x :=
    ((principalFrameBundle (m + 1)).1.surjective (f x)).choose_spec
  letI := frameModelTopology f A hA
  let chart (i : Σ N, FiniteFrames (m + 1) N) := frameModelTrivialization f A hA i.2
  let metric : LinearMap.BilinForm ℝ (Fin (m + 1) → ℝ) := dotProductBilin ℝ ℝ
  refine { Fiber := fun _ => Fin (m + 1) → ℝ, addGroup := inferInstance, module := inferInstance
           topology := inferInstance, Index := Σ N, FiniteFrames (m + 1) N
           total := frameModelHomeomorph f A hA, «over» := fun _ => rfl
           linear := fun x => linear_evalFrame (A x)
           metric := fun x v w => (frameCoordinates_metric (A x) v w).symm
           bundle := { chart := chart, covers := ?_, linear := ?_, metric := fun _ => metric
                       symmetric := fun _ => dotProduct_comm
                       positive := ?_, continuousMetric := ?_ } }
  · intro x
    change ∃ i : Σ N, FiniteFrames (m + 1) N, f x ∈ frameChart i.2
    generalize f x = p
    induction p using Quot.inductionOn with
    | _ q =>
      rcases q with ⟨N, P⟩
      obtain ⟨Q, rfl⟩ := finiteSpan_surjective (m + 1) N P
      exact ⟨⟨N, Q⟩, mem_frameChart_finiteSpan Q⟩
  · intro i
    refine ⟨fun x hx => ?_⟩
    change f x ∈ frameChart i.2 at hx
    constructor
    · intro v w
      simp only [chart, frameModelTrivialization_apply f A hA i.2 x hx, Matrix.mulVec_add]
    · intro c v
      simp only [chart, frameModelTrivialization_apply f A hA i.2 x hx, Matrix.mulVec_smul]
  · intro x v hv
    change 0 < v ⬝ᵥ v
    have he : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨j, hj⟩ := he
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (v k))
      ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
  · intro i
    have hc : Continuous (fun p : (chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
        p.2.1 ⬝ᵥ p.2.2) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).mul
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
    apply hc.congr
    intro p
    exact (frameModelTrivialization_metric f A hA i.2 p.1.val p.1.property p.2.1 p.2.2).symm

/-- Every continuous pullback of the positive-rank tautological bundle has a metric model. -/
theorem tautologicalModel_exists : Specs.tautologicalModelExistsType := by
  intro X _ m f
  exact ⟨tautologicalModel f⟩

open private universalVector_eval_injective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)

theorem universalVector_eq_of_same_plane {n : ℕ} {p q : UniversalTotal n}
    (hp : universalProjection n p = universalProjection n q)
    (hv : universalVector n p = universalVector n q) : p = q := by
  obtain ⟨⟨A, v⟩, rfl⟩ := (isQuotientMap_evalFrame n).surjective p
  obtain ⟨⟨B, w⟩, rfl⟩ := (isQuotientMap_evalFrame n).surjective q
  rw [projection_evalFrame, projection_evalFrame] at hp
  obtain ⟨g, hg, _⟩ := existsUnique_frameAction A B hp
  rw [← hg, evalFrame_action] at hv ⊢
  exact congrArg (fun z => evalFrame (A, z)) (universalVector_eval_injective A hv)

private theorem modelVectorInjective {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f) (x : X) :
    Function.Injective (B.vector x) := by
  intro a b he
  have hbase (v : B.Fiber x) :
      universalProjection (m + 1) (B.total ⟨x, v⟩).val.2 = f x :=
    (B.total ⟨x, v⟩).property.trans (congrArg f (B.over ⟨x, v⟩))
  have h := universalVector_eq_of_same_plane ((hbase a).trans (hbase b).symm) he
  have htot := B.total.injective (Subtype.ext (Prod.ext
    ((B.over ⟨x, a⟩).trans (B.over ⟨x, b⟩).symm) h))
  cases htot
  rfl

private def modelMap {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m) :
    C(TotalSpace (Euclidean (m + 1)) A.Fiber, TotalSpace (Euclidean (m + 1)) B.Fiber) := by
  let G : C(UniversalPullback f, UniversalPullback (ContinuousMap.id (BO (m + 1)))) :=
    ⟨fun z => ⟨(f z.val.1, z.val.2), z.property⟩,
      ((((f.continuous.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val).subtype_mk _)⟩
  exact ⟨fun z => B.total.symm (G (A.total z)), B.total.symm.continuous.comp
    (G.continuous.comp A.total.continuous)⟩

private theorem modelMap_proj {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m)
    (z : TotalSpace (Euclidean (m + 1)) A.Fiber) :
    (modelMap A B z).proj = f z.proj := by
  rw [← B.over (modelMap A B z)]
  change (B.total (B.total.symm _)).val.1 = _
  rw [B.total.apply_symm_apply]
  exact congrArg f (A.over z)

private def modelMapFiber {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m)
    (x : X) (v : A.Fiber x) : B.Fiber (f x) :=
  modelMap_proj A B ⟨x, v⟩ ▸ (modelMap A B ⟨x, v⟩).snd

private theorem totalSpace_eq_of_cast {X V : Type} {F : X → Type} {x : X}
    (z : TotalSpace V F) (h : z.proj = x) :
    (⟨x, h ▸ z.snd⟩ : TotalSpace V F) = z := by
  rcases z with ⟨y, z⟩
  cases h
  rfl

private theorem modelMap_mk {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m)
    (x : X) (v : A.Fiber x) :
    (⟨f x, modelMapFiber A B x v⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber) =
      modelMap A B ⟨x, v⟩ := by
  exact totalSpace_eq_of_cast _ (modelMap_proj A B ⟨x, v⟩)

private theorem modelMap_vector {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m)
    (x : X) (v : A.Fiber x) :
    B.vector (f x) (modelMapFiber A B x v) = A.vector x v := by
  unfold TautologicalModel.vector
  rw [modelMap_mk]
  change universalVector (m+1) (B.total (B.total.symm _)).val.2 = _
  rw [B.total.apply_symm_apply]
  rfl

/-- Canonical isometry from a metric model of a tautological pullback into
the universal metric model, preserving ambient vector coordinates. -/
theorem tautologicalModel_map {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (B : UniversalModel m) :
    ∃ g : MetricBundleMap A.bundle B.bundle f,
      ∀ x v, B.vector (f x) (g.fiber x v) = A.vector x v := by
  have hlinear (x : X) : IsLinearMap ℝ (modelMapFiber A B x) := by
    have hA : IsLinearMap ℝ (A.vector x) := A.linear x
    have hB : IsLinearMap ℝ (B.vector (f x)) := B.linear (f x)
    constructor
    · intro a b
      apply modelVectorInjective B (f x)
      rw [modelMap_vector, hA.map_add, hB.map_add]
      rw [modelMap_vector, modelMap_vector]
    · intro c a
      apply modelVectorInjective B (f x)
      rw [modelMap_vector, hA.map_smul, hB.map_smul, modelMap_vector]
  have hbij (x : X) : Function.Bijective (modelMapFiber A B x) := by
    refine ⟨fun a b h => modelVectorInjective A x ((modelMap_vector A B x a).symm.trans
      ((congrArg (B.vector (f x)) h).trans (modelMap_vector A B x b))), ?_⟩
    intro b
    let z := B.total ⟨f x, b⟩
    have hz : universalProjection (m + 1) z.val.2 = f x :=
      z.property.trans (B.over ⟨f x, b⟩)
    let y := A.total.symm ⟨(x, z.val.2), hz⟩
    have hy : y.proj = x := (A.over y).symm.trans
      (congrArg (fun p : UniversalPullback f => p.val.1) (A.total.apply_symm_apply _))
    have hy' : A.total y = ⟨(x, z.val.2), hz⟩ := A.total.apply_symm_apply _
    let a : A.Fiber x := hy ▸ y.snd
    have ha : (⟨x, a⟩ : TotalSpace (Euclidean (m+1)) A.Fiber) = y := by
      exact totalSpace_eq_of_cast y hy
    refine ⟨a, modelVectorInjective B (f x) ?_⟩
    rw [modelMap_vector]
    unfold TautologicalModel.vector
    rw [ha, hy']
  let g : ∀ x, A.Fiber x ≃ₗ[ℝ] B.Fiber (f x) := fun x =>
    LinearEquiv.ofBijective (IsLinearMap.mk' _ (hlinear x)) (hbij x)
  refine ⟨⟨g, ?_, ?_⟩, modelMap_vector A B⟩
  · intro x a b
    rw [B.metric, A.metric]
    change (∑' j, B.vector (f x) (modelMapFiber A B x a) j *
      B.vector (f x) (modelMapFiber A B x b) j) = _
    rw [modelMap_vector, modelMap_vector]
    rfl
  · exact (modelMap A B).continuous.congr (fun z => (congrArg (modelMap A B) (TotalSpace.eta z).symm).trans
    (modelMap_mk A B z.proj z.snd).symm)

open private continuousOn_frameSection continuous_chartVector evalFrame_chartVector
  evalFrame_eq_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

private abbrev ModelUnit (B : UniversalModel 0) := B.bundle.UnitVectors

private def unitFrameEval (B : UniversalModel 0) (A : Frames 1) : ModelUnit B := by
  let p : UniversalPullback (ContinuousMap.id (BO 1)) :=
    ⟨(span 1 A, evalFrame (A, 1)), projection_evalFrame _⟩
  let z := B.total.symm p
  refine ⟨z, ?_⟩
  change B.bundle.metric z.proj z.snd z.snd = 1
  rw [B.metric, TotalSpace.eta z, B.total.apply_symm_apply]
  change (∑' j, universalVector 1 (evalFrame (A, 1)) j *
    universalVector 1 (evalFrame (A, 1)) j) = _
  rw [frameCoordinates_metric]
  simp [dotProduct]

private theorem unitFrameEval_total (B : UniversalModel 0) (A : Frames 1) :
    (B.total (unitFrameEval B A).val).val = (span 1 A, evalFrame (A, 1)) := by
  change (B.total (B.total.symm _)).val = _
  rw [B.total.apply_symm_apply]

private theorem unitFrameEval_continuous (B : UniversalModel 0) :
    Continuous (unitFrameEval B) := by
  apply Continuous.subtype_mk
  exact B.total.symm.continuous.comp (((principalFrameBundle 1).1.continuous.prodMk
    ((isQuotientMap_evalFrame 1).continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _)

private theorem orthogonalLine_coefficient (g : Orthogonal 1) :
    g.val *ᵥ (1 : Fin 1 → ℝ) = fun _ => g.val 0 0 := by
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

private def orthogonalLineOfSquaredOne (r : ℝ) (hr : r * r = 1) : Orthogonal 1 :=
  ⟨Matrix.of (fun _ _ => r), (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using hr)⟩

private theorem evalFrame_one_act (A : Frames 1) (v : Fin 1 → ℝ) (hv : v 0 * v 0 = 1) :
    evalFrame (act A (orthogonalLineOfSquaredOne (v 0) hv), 1) = evalFrame (A, v) := by
  rw [evalFrame_action, orthogonalLine_coefficient]
  congr 2
  ext i
  fin_cases i
  rfl

private theorem unitFrameEval_bijective (B : UniversalModel 0) :
    Function.Bijective (unitFrameEval B) := by
  refine ⟨?_, ?_⟩
  · intro A D h
    have he := congrArg (fun q : ModelUnit B => (B.total q.val).val.2) h
    change (B.total (unitFrameEval B A).val).val.2 =
      (B.total (unitFrameEval B D).val).val.2 at he
    rw [unitFrameEval_total, unitFrameEval_total] at he
    obtain ⟨g, hg, hv⟩ := (evalFrame_eq_iff (A, 1) (D, 1)).1 he
    rw [orthogonalLine_coefficient] at hv
    have hentry : (1 : ℝ) = g.val 0 0 := congrFun hv 0
    have hone : g = 1 := Subtype.ext (by ext i j; fin_cases i; fin_cases j; exact hentry.symm)
    change A = act D g at hg
    rw [hg, hone, act_one]
  · intro q
    let z := B.total q.val
    obtain ⟨⟨A, v⟩, hv⟩ := (isQuotientMap_evalFrame 1).surjective z.val.2
    have hmetric := q.property
    change B.bundle.metric q.val.proj q.val.snd q.val.snd = 1 at hmetric
    rw [B.metric, TotalSpace.eta q.val] at hmetric
    change (∑' j, universalVector 1 z.val.2 j * universalVector 1 z.val.2 j) = 1 at hmetric
    rw [← hv, frameCoordinates_metric] at hmetric
    have hv' : v 0 * v 0 = 1 := by simpa [dotProduct, Fin.sum_univ_one] using hmetric
    let D := act A (orthogonalLineOfSquaredOne (v 0) hv')
    refine ⟨D, Subtype.ext (B.total.injective (Subtype.ext ?_))⟩
    rw [unitFrameEval_total]
    refine Prod.ext ?_ ((evalFrame_one_act A v hv').trans hv)
    change span 1 D = z.val.1
    rw [span_act, ← projection_evalFrame (A, v), hv]
    exact z.property

private def unitFrameEquiv (B : UniversalModel 0) : Frames 1 ≃ ModelUnit B :=
  Equiv.ofBijective (unitFrameEval B) (unitFrameEval_bijective B)

/-- Unit-frame evaluation is a homeomorphism. Locally its inverse rotates the
orthonormal chart frame by the (unit) coefficient in that chart. -/
private def unitFrameHomeomorphBO (B : UniversalModel 0) : Frames 1 ≃ₜ ModelUnit B := by
  let E := unitFrameEquiv B
  refine { toEquiv := E, continuous_toFun := unitFrameEval_continuous B, continuous_invFun := ?_ }
  let b : ModelUnit B → BO 1 := fun q => (B.total q.val).val.1
  let t : ModelUnit B → UniversalTotal 1 := fun q => (B.total q.val).val.2
  have hb : Continuous b := continuous_fst.comp (continuous_subtype_val.comp
    (B.total.continuous.comp continuous_subtype_val))
  have ht : Continuous t := continuous_snd.comp (continuous_subtype_val.comp
    (B.total.continuous.comp continuous_subtype_val))
  have htproj (q : ModelUnit B) : universalProjection 1 (t q) = b q :=
    (B.total q.val).property
  rw [continuous_iff_continuousAt]
  intro q
  have hcover : ∃ (N : ℕ) (Q : FiniteFrames 1 N), b q ∈ frameChart Q := by
    generalize b q = P
    induction P using Quot.inductionOn with
    | _ d =>
      rcases d with ⟨N, P⟩
      obtain ⟨Q, rfl⟩ := finiteSpan_surjective 1 N P
      exact ⟨N, Q, mem_frameChart_finiteSpan Q⟩
  obtain ⟨N, Q, hQ⟩ := hcover
  let U := b ⁻¹' frameChart Q
  have hU : IsOpen U := (isOpen_frameChart Q).preimage hb
  let c : U → Fin 1 → ℝ := fun y => chartVector Q ⟨t y.val, (htproj y.val).symm ▸ y.property⟩
  have hc : Continuous c := (continuous_chartVector Q).comp
    ((ht.comp continuous_subtype_val).subtype_mk _)
  have he (y : U) : evalFrame (frameSection Q (b y.val), c y) = t y.val := by
    have hz := evalFrame_chartVector Q ⟨t y.val, (htproj y.val).symm ▸ y.property⟩
    change evalFrame (frameSection Q (universalProjection 1 (t y.val)), c y) = t y.val at hz
    rw [htproj] at hz
    exact hz
  have hunit (y : U) : c y 0 * c y 0 = 1 := by
    have h := y.val.property
    change B.bundle.metric y.val.val.proj y.val.val.snd y.val.val.snd = 1 at h
    rw [B.metric, TotalSpace.eta y.val.val] at h
    change (∑' j, universalVector 1 (t y.val) j * universalVector 1 (t y.val) j) = 1 at h
    rw [← he y, frameCoordinates_metric] at h
    simpa [dotProduct, Fin.sum_univ_one] using h
  let k : U → Orthogonal 1 := fun y => orthogonalLineOfSquaredOne (c y 0) (hunit y)
  have hk : Continuous k := (continuous_matrix fun _ _ => (continuous_apply 0).comp hc).subtype_mk _
  have hsection : Continuous (fun y : U => frameSection Q (b y.val)) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection Q)).comp
      ((hb.comp continuous_subtype_val).subtype_mk (fun y : U => y.property))
  have hl := (principalFrameBundle 1).2.1.comp (hsection.prodMk hk)
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hQ)
  apply continuousOn_iff_continuous_domRestrict.2
  apply hl.congr
  intro y
  apply E.injective
  change unitFrameEval B (act (frameSection Q (b y.val)) (k y)) = E (E.symm y.val)
  rw [E.apply_symm_apply]
  apply Subtype.ext
  apply B.total.injective
  apply Subtype.ext
  rw [unitFrameEval_total]
  refine Prod.ext ?_ ((evalFrame_one_act _ _ (hunit y)).trans (he y))
  change span 1 (act (frameSection Q (b y.val)) (k y)) = b y.val
  rw [span_act, span_frameSection Q _ y.property]

open private continuousLimit_iff continuousInverseOn from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private frameSection_on normalizeFrame from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

theorem continuous_universalVector (n : ℕ) : Continuous (universalVector n) := by
  apply (continuousLimit_iff _).2
  intro N
  apply continuous_pi
  intro i
  by_cases hi : i < N
  · exact (continuous_apply (⟨i, hi⟩ : Fin N)).comp
      (continuous_snd.comp continuous_subtype_val) |>.congr (fun q => by
        change q.val.2 ⟨i, hi⟩ = if h : i < N then q.val.2 ⟨i, h⟩ else 0
        rw [dite_eq_left hi])
  · exact continuous_const.congr (fun q => by
      change (0 : ℝ) = if h : i < N then q.val.2 ⟨i, h⟩ else 0
      rw [dite_eq_right hi])

private def frameRows {n : ℕ} (N : ℕ) (Q : Frames n) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j => universalVector n (evalFrame (Q, Pi.single j 1)) i

private theorem continuous_frameRows (n N : ℕ) : Continuous (@frameRows n N) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (i : ℕ)).comp ((continuous_universalVector n).comp
    ((isQuotientMap_evalFrame n).continuous.comp (continuous_id.prodMk continuous_const)))

private theorem stage_frameRows {n N : ℕ} (Q : FiniteFrames n N) :
    frameRows N (ofStage (includeFrame n) N Q) = Q.val := by
  ext i j
  change (if h : i.val < N then (Q.val *ᵥ Pi.single j 1) ⟨i.val, h⟩ else 0) = _
  rw [dite_eq_left i.is_lt, Matrix.mulVec_single_one]
  rfl

private theorem frameRows_mulVec {n : ℕ} (N : ℕ) (A : Frames n) (v : Fin n → ℝ) :
    frameRows N A *ᵥ v = fun i : Fin N => universalVector n (evalFrame (A, v)) i := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨M, A⟩
    ext i
    change (∑ j, (if h : i.val < M then (A.val *ᵥ Pi.single j 1) ⟨i.val, h⟩ else 0) * v j) =
      if h : i.val < M then (A.val *ᵥ v) ⟨i.val, h⟩ else 0
    by_cases hi : i.val < M
    · simp only [hi, dite_true, Matrix.mulVec_single_one]
      rfl
    · simp [hi]

/-- Base and ambient vector coordinates detect continuity of maps to the actual
tautological total space. A finite set of rows of an orthonormal frame suffices
locally because the Gram matrix of these rows is invertible nearby. -/
theorem continuous_universalTotal_of_coordinates {X : Type} [TopologicalSpace X]
    {n : ℕ} (g : X → UniversalTotal n) (hb : Continuous (universalProjection n ∘ g))
    (hv : Continuous (universalVector n ∘ g)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := universalProjection n ∘ g
  have hcover : ∃ (N : ℕ) (Q : FiniteFrames n N) (P : Grassmannian n N),
      b x = ofStage (coordinateInclusion n) N P ∧ b x ∈ frameChart Q := by
    generalize b x = p
    induction p using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨N, P⟩
      obtain ⟨Q, rfl⟩ := finiteSpan_surjective n N P
      exact ⟨N, Q, finiteSpan Q, rfl, mem_frameChart_finiteSpan Q⟩
  obtain ⟨N, Q, P, hx, hQ⟩ := hcover
  let U : Set X := b ⁻¹' frameChart Q
  have hU : IsOpen U := (isOpen_frameChart Q).preimage hb
  let s : U → Frames n := fun y => frameSection Q (b y.val)
  have hs : Continuous s :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection Q)).comp
      ((hb.comp continuous_subtype_val).subtype_mk (fun y : U => y.property))
  let R : U → Matrix (Fin N) (Fin n) ℝ := frameRows N ∘ s
  have hR : Continuous R := (continuous_frameRows n N).comp hs
  let M : U → Matrix (Fin n) (Fin n) ℝ := fun y => (R y)ᵀ * R y
  have hM : Continuous M := (hR.matrix_transpose).matrix_mul hR
  let V : Set U := {y | (M y).det ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun hM.matrix_det continuous_const
  have hxV : (⟨x, hQ⟩ : U) ∈ V := by
    change ((frameRows N (frameSection Q (b x)))ᵀ * frameRows N (frameSection Q (b x))).det ≠ 0
    have h := frameSection_on Q P (hx ▸ hQ)
    rw [hx, h, stage_frameRows]
    generalize normalizeFrame _ _ = D
    rw [D.property, Matrix.det_one]
    exact one_ne_zero
  let w : V → (Fin N → ℝ) := fun y i => universalVector n (g y.val.val) i
  have hw : Continuous w := continuous_pi fun i =>
    ((continuous_apply (i : ℕ)).comp hv).comp (continuous_subtype_val.comp continuous_subtype_val)
  let c : V → (Fin n → ℝ) := fun y => (M y.val)⁻¹ *ᵥ ((R y.val)ᵀ *ᵥ w y)
  have hc : Continuous c :=
    (continuousInverseOn (hM.comp continuous_subtype_val) (fun y : V => y.property)).matrix_mulVec
      (((hR.comp continuous_subtype_val).matrix_transpose).matrix_mulVec hw)
  have hformula (y : V) : evalFrame (s y.val, c y) = g y.val.val := by
    let v := chartVector Q ⟨g y.val.val, y.val.property⟩
    have hcomp : evalFrame (s y.val, v) = g y.val.val :=
      evalFrame_chartVector Q ⟨g y.val.val, y.val.property⟩
    have hv' : R y.val *ᵥ v = w y := by
      change frameRows N (s y.val) *ᵥ v = _
      rw [frameRows_mulVec, hcomp]
    have hcv : c y = v := by
      change (M y.val)⁻¹ *ᵥ ((R y.val)ᵀ *ᵥ w y) = _
      rw [← hv', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change ((M y.val)⁻¹ * M y.val) *ᵥ v = v
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr y.property), Matrix.one_mulVec]
    rw [hcv, hcomp]
  have hrestrict : Continuous (g ∘ Subtype.val ∘ Subtype.val : V → UniversalTotal n) :=
    ((isQuotientMap_evalFrame n).continuous.comp
      ((hs.comp continuous_subtype_val).prodMk hc)).congr hformula
  have ho : IsOpenEmbedding (Subtype.val ∘ Subtype.val : V → X) :=
    hU.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  exact (ho.continuousAt_iff (x := ⟨⟨x, hQ⟩, hxV⟩)).mp hrestrict.continuousAt

end TautologicalCoordinates

section MetricLineCover

open Bundle
open JointGeometry.Flags.Specs (lineAtlasOfMetric)
open JointGeometry.ThomIso.Specs (FiberNorm)
open JointGeometry.EulerBundle.Specs (UnitVectors IsUnitCover)
open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle)
open _root_.Specs.Geo0702.Spin.Lines (Sign liftTransitions FramePrincipalType FramePrincipalFormula)
open Geo0702.Spin.Projectivization (tautologicalPresentation)
open Geo0702.Spin.ProjectiveFormula (rankOneProjection)
open SmoothManifolds.ModelData (Euclidean)
open private lineNorm unitNormHomeomorph transferPrincipal from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private unitFrameHomeomorph from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
open private toFrames toFrames_antipodal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

/-- The signed frame cover of any metrized line is carried by its unit vectors. -/
private theorem metricLineCover (B : UniversalModel 0) :
    ∃ P : SignBundle (BO 1) (UnitVectors (lineAtlasOfMetric B.bundle) (lineNorm B.bundle)),
      IsUnitCover (lineAtlasOfMetric B.bundle) (lineNorm B.bundle) P := by
  obtain ⟨_, T⟩ := tautologicalPresentation B.bundle
  obtain ⟨A, hA⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions T.transitions)
  let base := rankOneProjection B.bundle
  let f : C(BO 1, B.bundle.Space) := ⟨base.symm, base.symm.continuous⟩
  let Q := _root_.Specs.Geo0702.Core.Principal.pullback A f f.continuous
  let e := (unitNormHomeomorph B.bundle).trans
    (unitFrameHomeomorph B.bundle T A hA)
  have he (q : UnitVectors (lineAtlasOfMetric B.bundle) (lineNorm B.bundle)) :
      A.proj (e q) = B.bundle.quotient (unitNormHomeomorph B.bundle q) := hA.1 _
  have hbase (q : UnitVectors (lineAtlasOfMetric B.bundle) (lineNorm B.bundle)) :
      base (A.proj (e q)) = q.val.proj := by rw [he]; rfl
  let j : _ ≃ₜ
      _root_.Specs.Geo0702.Core.Principal.PullbackTotal A f :=
    { toFun := fun p => ⟨(base (A.proj p), p), base.symm_apply_apply _⟩
      invFun := fun q => q.val.2
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext ((base.toEquiv.eq_symm_apply).mp
        q.property.symm) rfl)
      continuous_toFun := ((base.continuous.comp A.continuous_proj).prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_subtype_val.snd }
  let P := transferPrincipal Q (e.trans j)
  refine ⟨P, hbase, ?_⟩
  intro q g
  rcases sign_cases g.down with hg | hg
  · obtain rfl : g = 1 := ULift.ext hg
    rw [P.action.act_one]
    change q.val = ⟨q.val.proj, ((1 : Sign) : ℝ) • q.val.snd⟩
    rw [show ((1 : Sign) : ℝ) = 1 from rfl, one_smul]
    exact (TotalSpace.eta q.val).symm
  · obtain rfl : g = ULift.up (-1 : Sign) := ULift.ext hg
    let q' := (unitNormHomeomorph B.bundle).symm (B.bundle.antipodal (unitNormHomeomorph B.bundle q))
    have hAct : P.action.act q (ULift.up (-1 : Sign)) = q' := by
      apply (e.trans j).injective
      change (e.trans j) ((e.trans j).symm (Q.action.act ((e.trans j) q) _)) =
        (e.trans j) q'
      rw [Homeomorph.apply_symm_apply]
      have hq' : unitNormHomeomorph B.bundle q' =
          B.bundle.antipodal (unitNormHomeomorph B.bundle q) :=
        (unitNormHomeomorph B.bundle).apply_symm_apply _
      apply Subtype.ext
      apply Prod.ext
      · change base (A.proj (e q)) = base (A.proj (e q'))
        rw [he, he, hq']
        exact congrArg base (Quotient.sound (Or.inr rfl)).symm
      · change A.action.act (e q) (ULift.up (-1 : Sign)) = e q'
        rw [hA.2.1]
        change _ = toFrames B.bundle T (unitNormHomeomorph B.bundle q')
        rw [hq', toFrames_antipodal]
        rfl
    rw [hAct]
    change (⟨q.val.proj, -q.val.snd⟩ : TotalSpace (Euclidean 1) B.Fiber) =
      ⟨q.val.proj, ((-1 : Sign) : ℝ) • q.val.snd⟩
    simp

open JointGeometry.RPInfinite.Specs (Sphere sphereStage antipode projection coordinates)
open UniversalBundle (ofStage UniversalTotal universalProjection)
open UniversalClassifying (Frames includeFrame span universalVector)
open _root_.Specs.JointGeometry.GEO13_UniversalClassifying_Projective (IsRankOneComparison)

private theorem modelTotal_ext {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m+1))} (B : TautologicalModel f)
    {p q : TotalSpace (Euclidean (m+1)) B.Fiber}
    (hp : p.proj = q.proj)
    (hv : B.vector p.proj p.snd = B.vector q.proj q.snd) : p = q := by
  apply B.total.injective
  apply Subtype.ext
  have he : (B.total p).val.1 = (B.total q).val.1 :=
    (B.over p).trans (hp.trans (B.over q).symm)
  exact Prod.ext he (universalVector_eq_of_same_plane
    (((B.total p).property.trans (congrArg f he)).trans (B.total q).property.symm)
    (by simpa only [TautologicalModel.vector, TotalSpace.eta] using hv))

theorem universalLineNormalization (B : UniversalModel 0)
    (e : Projective ≃ₜ BO 1) (he : IsRankOneComparison e)
    (u : H F₂ space 1) (hu : IsProjectiveGenerator u) :
    HasLineNormalization B e u := by
  obtain ⟨col, F₀, hcol, _, _, hproj⟩ := he
  obtain ⟨P, hP⟩ := metricLineCover B
  let F := F₀.trans ((unitFrameHomeomorphBO B).trans (unitNormHomeomorph B.bundle).symm)
  have hFd (x : Sphere) : (F x).val = (unitFrameEval B (F₀ x)).val := rfl
  have hf (x : Sphere) : P.proj (F x) = e (projection x) := by
    rw [hP.1, hFd, ← B.over]
    exact (congrArg Prod.fst (unitFrameEval_total B (F₀ x))).trans (hproj x).symm
  have hv (x : Sphere) : B.vector (F x).val.proj (F x).val.snd = x.val := by
    change universalVector 1 (B.total (F x).val).val.2 = x.val
    rw [hFd, unitFrameEval_total]
    obtain ⟨n, v, hv⟩ := x.property
    have hx : x = sphereStage n v := Subtype.ext hv.symm
    rw [hx, (hcol n v).2.2.2.2.1]
    funext j
    change (if hj : j < n+1 then ((col n v).val *ᵥ (1 : Fin 1 → ℝ)) ⟨j, hj⟩ else 0) =
      coordinates n v j
    by_cases hj : j < n+1
    · simp only [coordinates, hj, dite_true, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
        Fin.sum_univ_one]
      apply (hcol n v).1
    · simp [coordinates, hj]
  refine lineNormalization_of_unitCover B e u hu (lineNorm B.bundle) P F ?_ hP hf hv ?_
  · intro p
    apply Real.sq_sqrt
    by_cases h : p.snd = 0
    · simp [h]
    · exact (B.bundle.positive _ _ h).le
  · intro x
    have ha : projection (antipode x) = projection x :=
      Quotient.sound (Or.inr rfl)
    apply Subtype.ext
    refine modelTotal_ext B ?_ ?_
    · rw [← hP.1, ← hP.1, P.proj_act, hf, hf, ha]
    · rw [hv, hP.2]
      change (antipode x).val = B.vector (F x).val.proj (((-1 : Sign) : ℝ) • (F x).val.snd)
      have hlin : IsLinearMap ℝ (B.vector (F x).val.proj) := B.linear _
      rw [hlin.map_smul, hv]
      simp [antipode]

end MetricLineCover

end JointGeometry.BO.BundleGeometry
