import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionGeometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0602
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Immersion.ImmersionGeometry

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.MetricSplittingData
  SmoothManifolds.BundleMetricData SmoothManifolds.ConstantRankData SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GaussWeingartenData
  P202.CurveConnectionData
open P202.Geometry
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.ImmersionGeometry
open Set Filter
open scoped Topology

universe u
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
  {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T}

theorem inducedMetric_exists : InducedMetric.{u} := by
  intro n m a b M N _ _ S T F i h
  have hi : SmoothManifolds.MapClassData.IsImmersion S T F := fun p =>
    (SmoothManifolds.MapClasses.smooth_tangent_invariants S T F i.smooth p
      (i.differential p) (i.isDifferential p)).2.1.mpr (i.injective p)
  obtain ⟨g, hg⟩ := Geo0701.C0101.metric_distance.2.1 S T F i.smooth hi h
  exact ⟨g, fun p v w => by
    rw [GaussWeingarten.immersion_differential_eq i p]
    exact (hg p v w).symm⟩

theorem shape_selfAdjoint : ShapeSelfAdjointType.{u} := by
  intro n m a b M N _ _ S T F i g h G p ξ v w
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  calc
    pairing g p (G.shape p ξ v) w = G.normalMetric.form p (G.secondFundamental p v w) ξ :=
      G.shape_pairing p ξ v w
    _ = G.normalMetric.form p (G.secondFundamental p w v) ξ :=
      congrArg (fun z => G.normalMetric.form p z ξ) (G.secondFundamental_symmetric p v w)
    _ = pairing g p (G.shape p ξ w) v := (G.shape_pairing p ξ w v).symm
    _ = pairing g p v (G.shape p ξ w) := g.symmetric p _ _

private theorem map_tangent_sub (p : M) (x y : TangentSpace S p) :
    i.differential p (x - y) = i.differential p x + (-i.differential p y) := by
  rw [LeviCivita.tangent_sub_as_add, map_add, map_smul,
    ← GaussWeingarten.tangent_neg_as_smul]

section Formula

variable (G : Geometry i g h) (C : Connection (tangentBundle S))

local notation "P" => ambientBundle i
local notation "W" => G.splitting

private theorem upstreamConclusion (hC : IsLeviCivita g C) :
    GaussWeingartenConclusion i P G.ambientMetric g C G.ambientConnection W := by
  letI := (P).space.topology
  have hi p v w : G.ambientMetric.form p (i.differential p v) (i.differential p w) =
      pairing g p v w := by
    rw [G.ambientForm]
    exact G.isometric p v w
  have hD : P202.TorsionMetricData.MetricCompatible (P).space.bundle
      G.ambientConnection G.ambientMetric := by
    intro X s t p
    simp only [G.ambientForm]
    exact TorsionAndMetric.metric_map_product (tangentBundle T) h G.ambientLeviCivita
      G.isAmbientLeviCivita.2 F i.smooth P G.ambientConnection G.isPullback X s t p
  exact GaussWeingarten.gaussWeingartenConclusion i P G.ambientMetric W g hi
    G.ambientLeviCivita G.isAmbientLeviCivita.1 G.ambientConnection G.isPullback hD C hC

private def tangentLift :
    letI := (P).space.topology
    Field S →ₗ[ℝ] Section (P).space.bundle :=
  letI := (P).space.topology
  GaussWeingarten.mapSections (tangentBundle S) (P).space.bundle
    (GaussWeingarten.differentialMorphism i P)

private def normalLift :
    letI := (P).space.topology
    letI := (W).orthogonal.right.topology
    Section (W).orthogonal.right.bundle →ₗ[ℝ] Section (P).space.bundle :=
  letI := (P).space.topology
  letI := (W).orthogonal.right.topology
  GaussWeingarten.mapSections (W).orthogonal.right.bundle (P).space.bundle
    (GaussWeingarten.normalInclusionMorphism i P G.ambientMetric W)

private theorem formulaParts (hC : IsLeviCivita g C) :
    letI := (P).space.topology
    letI := (W).orthogonal.right.topology
    letI := (normalSpace i G.ambientMetric W).topology
    (∀ X Y : Field S, ∀ p,
      (G.ambientConnection.cov X (tangentLift (i := i) Y)).val p =
        i.differential p ((C.cov X Y).val p) +
          (G.secondFundamental p (X.val p) (Y.val p)).val) ∧
    (∀ (X : Field S) (ξ : Section (W).orthogonal.right.bundle), ∀ p,
      (G.ambientConnection.cov X (normalLift G ξ)).val p =
        -i.differential p (G.shape p (ξ.val p) (X.val p)) +
          ((G.normalConnection.cov X ξ).val p).val) := by
  letI := (P).space.topology
  letI := (W).orthogonal.right.topology
  obtain ⟨CT, CN, _, B, A, _, _, _, hGauss, hWein, _, _, _, hA, _⟩ :=
    upstreamConclusion G C hC
  have hB (X Y : Field S) (p : M) : B p (X.val p) (Y.val p) =
      G.secondFundamental p (X.val p) (Y.val p) := by
    obtain ⟨V, hV, _, hB, _⟩ := hGauss X Y
    obtain ⟨U, hU, hG⟩ := G.secondFundamental_eq_projection X Y
    have he : V = U := ConnectionForms.section_ext (fun q => (hV q).trans (hU q).symm)
    rw [he] at hB
    exact (hB p).trans (hG p).symm
  constructor
  · intro X Y p
    obtain ⟨V, hV, _, _, he⟩ := hGauss X Y
    have hV' : V = tangentLift (i := i) Y := ConnectionForms.section_ext hV
    rw [hV'] at he
    rw [he p, hB X Y p]
  · intro X ξ p
    obtain ⟨U, hU, hN, _, he⟩ := hWein X ξ
    obtain ⟨V, hV, hGN⟩ := G.normalConnection_eq_projection X ξ
    have hUV : U = V := ConnectionForms.section_ext (fun q => (hU q).trans (hV q).symm)
    rw [hUV] at hN
    letI := (normalSpace i G.ambientMetric W).topology
    have hN' : (CN.cov X ξ).val p = (G.normalConnection.cov X ξ).val p :=
      (hN p).trans (hGN p).symm
    have hA' : A p (ξ.val p) (X.val p) = G.shape p (ξ.val p) (X.val p) := by
      apply LeviCivita.pairing_ext g p
      intro Y
      erw [hA, G.shape_pairing, hB X Y p, G.normalForm, G.ambientForm]
    have hU' : U = normalLift G ξ := ConnectionForms.section_ext hU
    rw [hU'] at he
    rw [he p, hN', hA']

theorem gaussWeingarten : GaussWeingartenType.{u} := by
  intro n m a b M N _ _ S T F i g h G C hC
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  intro X Y ξ
  obtain ⟨hGauss, hWein⟩ := formulaParts G C hC
  refine ⟨tangentLift (i := i) Y + normalLift G ξ, fun _ => rfl, ?_⟩
  intro p
  erw [map_add, ConnectionForms.section_add_apply, hGauss, hWein, map_tangent_sub]
  abel

theorem curvatureGeometry : CurvatureGeometryType.{u} := by
  intro n m a b M N _ _ S T F i g h G C hC
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  obtain ⟨hGauss, hWein⟩ := formulaParts G C hC
  let NB := G.splitting.orthogonal.right.bundle
  let B := GaussCodazziRicci.bilinearSections (tangentBundle S) (tangentBundle S) NB
    G.secondFundamental G.secondFundamental_smooth
  let A := GaussCodazziRicci.bilinearSections NB (tangentBundle S) (tangentBundle S)
    G.shape G.shape_smooth
  refine ⟨{
    CN := G.normalConnection
    second := B
    shape := A
    tangentLift := tangentLift (i := i)
    normalLift := normalLift G
    tangentLift_val := fun _ _ => rfl
    normalLift_val := fun _ _ => rfl
    B := G.secondFundamental
    A := G.shape
    second_val := fun _ _ _ => rfl
    shape_val := fun _ _ _ => rfl
    gauss := ?_
    weingarten := ?_
    symmetric := G.secondFundamental_symmetric
    adjoint := ?_
    selfAdjoint := shape_selfAdjoint G
  }, rfl, rfl, rfl⟩
  · intro X Y
    exact ConnectionForms.section_ext (hGauss X Y)
  · intro X ξ
    apply ConnectionForms.section_ext
    intro p
    simp only [ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply]
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    change _ = (-1 : ℝ) • i.differential p (G.shape p (ξ.val p) (X.val p)) +
      ((G.normalConnection.cov X ξ).val p).val
    rw [← GaussWeingarten.tangent_neg_as_smul]
    exact hWein X ξ p
  · intro p ξ v w
    erw [G.shape_pairing, G.normalForm, G.ambientForm] <;> rfl

/-- The ambient Gauss, Codazzi and Ricci equations use the supplied immersion
geometry, with the same normal connection and tensors. -/
theorem ambientEquations (hC : IsLeviCivita g C)
    (R₀ : P202.CurvatureData.CurvatureTensor S)
    (R : P202.CurvatureData.CurvatureTensor T)
    (hR₀ : P202.CurvatureData.RepresentsCurvature C R₀)
    (hR : P202.CurvatureData.RepresentsCurvature G.ambientLeviCivita R) :
    letI := (P).space.topology
    letI := (W).orthogonal.right.topology
    ∃ K : P202.CurvatureEquationsData.Geometry i P G.ambientMetric W g C G.ambientConnection,
      K.CN = G.normalConnection ∧ K.B = G.secondFundamental ∧ K.A = G.shape ∧
        P202.CurvatureEquationsData.AmbientEquations K R₀ R := by
  letI := (P).space.topology
  letI := (W).orthogonal.right.topology
  obtain ⟨K, hCN, hB, hA⟩ := curvatureGeometry G C hC
  have hi p v w : G.ambientMetric.form p (i.differential p v) (i.differential p w) =
      pairing g p v w := by
    rw [G.ambientForm]
    exact G.isometric p v w
  exact ⟨K, hCN, hB, hA, GaussCodazziRicci.ambient_equations i P G.ambientMetric W
    g C G.ambientLeviCivita G.ambientConnection hC G.isAmbientLeviCivita.1 hi G.isPullback
    R₀ R hR₀ hR K⟩

end Formula

section Comparison

variable (G H : Geometry i g h)

private theorem ambientConnection_eq :
    G.ambientConnection = H.ambientConnection := by
  letI := (ambientBundle i).space.topology
  have hK := LeviCivita.uniqueness h G.ambientLeviCivita H.ambientLeviCivita
    G.isAmbientLeviCivita H.isAmbientLeviCivita
  apply PullbackConnections.uniqueness (tangentBundle T) F i.smooth
    (ambientBundle i) G.ambientLeviCivita
  · exact G.isPullback
  · rw [hK]
    exact H.isPullback

private theorem tangentProjection_eq (p : M) (z : TangentSpace T (F p)) :
    tangentProjection i G.ambientMetric G.splitting p z =
      tangentProjection i H.ambientMetric H.splitting p z := by
  letI := (ambientBundle i).space.topology
  have pair (K : Geometry i g h) (v : TangentSpace S p) :
      h.form (F p) z (i.differential p v) =
        pairing g p (tangentProjection i K.ambientMetric K.splitting p z) v := by
    rw [← K.ambientForm p]
    exact GaussWeingarten.pairing_tangentProjection i (ambientBundle i)
      K.ambientMetric K.splitting g
      (fun q x y => by rw [K.ambientForm q]; exact K.isometric q x y) p z v
  apply LeviCivita.pairing_ext g p
  intro X
  exact (pair G (X.val p)).symm.trans (pair H (X.val p))

private theorem normalProjection_val_eq (p : M) (z : TangentSpace T (F p)) :
    (normalProjection i G.ambientMetric G.splitting p z).val =
      (normalProjection i H.ambientMetric H.splitting p z).val := by
  letI := (ambientBundle i).space.topology
  have split (K : Geometry i g h) :
      i.differential p (tangentProjection i K.ambientMetric K.splitting p z) +
        (normalProjection i K.ambientMetric K.splitting p z).val = z :=
    GaussWeingarten.projection_decomposition i (ambientBundle i)
      K.ambientMetric K.splitting p z
  apply add_left_cancel (a := i.differential p
    (tangentProjection i H.ambientMetric H.splitting p z))
  rw [← tangentProjection_eq G H p z, split G, tangentProjection_eq G H p z, split H]

private theorem compareNormal_val (p : M) (ξ : NormalFiber i G.ambientMetric p) :
    (normalProjection i H.ambientMetric H.splitting p ξ.val).val = ξ.val := by
  rw [← normalProjection_val_eq G H]
  exact congrArg Subtype.val (GaussWeingarten.normalProjection_normal i (ambientBundle i)
    G.ambientMetric G.splitting p ξ)

private def compareNormal :
    letI := (ambientBundle i).space.topology
    letI := G.splitting.orthogonal.right.topology
    letI := H.splitting.orthogonal.right.topology
    SmoothBundleIso G.splitting.orthogonal.right.bundle H.splitting.orthogonal.right.bundle := by
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI := H.splitting.orthogonal.right.topology
  let cmp (G H : Geometry i g h) (p : M) :
      NormalFiber i G.ambientMetric p →ₗ[ℝ] NormalFiber i H.ambientMetric p :=
    (normalProjection i H.ambientMetric H.splitting p).comp
      (NormalFiber i G.ambientMetric p).subtype
  let e (p : M) : NormalFiber i G.ambientMetric p ≃ₗ[ℝ] NormalFiber i H.ambientMetric p :=
    { cmp G H p with
      invFun := cmp H G p
      left_inv := fun ξ => Subtype.ext ((compareNormal_val H G p (cmp G H p ξ)).trans
        (compareNormal_val G H p ξ))
      right_inv := fun ξ => Subtype.ext ((compareNormal_val G H p (cmp H G p ξ)).trans
        (compareNormal_val H G p ξ)) }
  refine ⟨e, ?_, ?_⟩
  · intro q
    exact SmoothManifolds.manifoldContDiffAt_comp
      (ambientBundle i).space.bundle.totalManifold.smoothStructure.property.1.1
      ((GaussWeingarten.normalInclusionMorphism i (ambientBundle i)
        G.ambientMetric G.splitting).smooth q)
      ((GaussWeingarten.normalProjectionMorphism i (ambientBundle i)
        H.ambientMetric H.splitting).smooth _)
  · intro q
    exact SmoothManifolds.manifoldContDiffAt_comp
      (ambientBundle i).space.bundle.totalManifold.smoothStructure.property.1.1
      ((GaussWeingarten.normalInclusionMorphism i (ambientBundle i)
        H.ambientMetric H.splitting).smooth q)
      ((GaussWeingarten.normalProjectionMorphism i (ambientBundle i)
        G.ambientMetric G.splitting).smooth _)

theorem splitting_independent : SplittingIndependentType.{u} := by
  intro n m a b M N _ _ S T F i g h G H
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI := H.splitting.orthogonal.right.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  letI := (normalSpace i H.ambientMetric H.splitting).topology
  let Φ := compareNormal G H
  have hΦ p (ξ : NormalFiber i G.ambientMetric p) : (Φ.equiv p ξ).val = ξ.val :=
    compareNormal_val G H p ξ
  have hD := ambientConnection_eq G H
  have hB (p : M) (v w : TangentSpace S p) :
      Φ.equiv p (G.secondFundamental p v w) = H.secondFundamental p v w := by
    obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
    obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p w
    obtain ⟨U, hU, hUG⟩ := G.secondFundamental_eq_projection X Y
    obtain ⟨V, hV, hVH⟩ := H.secondFundamental_eq_projection X Y
    have hUV : U = V := ConnectionForms.section_ext (fun q => (hU q).trans (hV q).symm)
    apply Subtype.ext
    rw [hΦ, ← hX, ← hY, hUG p, hVH p, hUV, hD]
    exact normalProjection_val_eq G H p _
  refine ⟨Φ, hΦ, tangentProjection_eq G H, ?_, hD, ?_, ?_, hB, ?_⟩
  · intro p x
    apply Subtype.ext
    exact (hΦ p _).trans (normalProjection_val_eq G H p x)
  · intro p ξ η
    erw [H.normalForm, G.normalForm, hΦ p ξ, hΦ p η]
  · intro X ξ η he p
    obtain ⟨U, hU, hUG⟩ := G.normalConnection_eq_projection X ξ
    obtain ⟨V, hV, hVH⟩ := H.normalConnection_eq_projection X η
    have hUV : U = V := ConnectionForms.section_ext (fun q => by
      rw [hU q, hV q, he q]
      exact (hΦ q (ξ.val q)).symm)
    apply Subtype.ext
    erw [hΦ p ((G.normalConnection.cov X ξ).val p), hUG p, hVH p, hUV, hD]
    exact (normalProjection_val_eq G H p _).symm
  · intro p ξ v
    apply LeviCivita.pairing_ext g p
    intro Y
    rw [H.shape_pairing, G.shape_pairing, ← hB, H.normalForm, G.normalForm]
    exact congrArg₂ (fun x y => pairing h (F p) x y)
      (hΦ p (G.secondFundamental p v (Y.val p))) (hΦ p ξ)

end Comparison

section Curves

open SmoothManifolds.FrameData
open P202.Geometry.CurveCovariantDerivative (exists_coefficients_deriv
  coefficientsAlong_of_mem derivative_add derivative_section_field
  derivative_smul covariantDerivative_unique)

private theorem derivative_congr
    {r : ℕ} {ι : Type*} {E : M → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    {f f' : (s : ℝ) → E (c s)} {d : E (c t)}
    (hd : HasCovariantDerivativeWithinAt C c f J t d)
    (he : ∀ᶠ s in 𝓝[J] t, f s = f' s) :
    HasCovariantDerivativeWithinAt C c f' J t d := by
  obtain ⟨v, hv, U, hU, e, hp, α, hα, hde⟩ := hd
  have hcoeff : coefficientsAlong e c f =ᶠ[𝓝[J] t] coefficientsAlong e c f' := by
    filter_upwards [he] with s hs
    simp only [coefficientsAlong, hs]
  refine ⟨v, hv, U, hU, e, hp, α, hα.congr_of_eventuallyEq_of_mem hcoeff.symm ht, ?_⟩
  rw [hde]
  unfold frameDerivative
  rw [hcoeff.eq_of_nhdsWithin ht]

private theorem derivative_sum
    {r : ℕ} {ι : Type*} {E : M → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) {v : TangentSpace S (c t)}
    (hv : HasVelocityWithinAt S c J t v)
    {k : ℕ} (I : Finset (Fin k)) (f : Fin k → (s : ℝ) → E (c s))
    (d : Fin k → E (c t))
    (hf : ∀ j ∈ I, HasCovariantDerivativeWithinAt C c (f j) J t (d j)) :
    HasCovariantDerivativeWithinAt C c (fun s => ∑ j ∈ I, f j s) J t (∑ j ∈ I, d j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) v
    rw [← hX] at hv
    simpa only [Finset.sum_empty, map_zero, ConnectionForms.section_zero_apply] using
      derivative_section_field C (0 : Section B) X ht hv
  | @insert j I hj ih =>
    simpa only [Finset.sum_insert hj] using derivative_add C ht hJ
      (hf j (Finset.mem_insert_self _ _))
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

/-- A pointwise bundle map transports the curve derivative with the correction
specified by its action on sections. Extend only a local frame near the
point and use the differentiated scalar coefficients of the given field. -/
private theorem derivative_map
    {r k : ℕ} {ι κ : Type*} {E : M → Type*} {H : N → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ q, AddCommGroup (H q)] [∀ q, Module ℝ (H q)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) H)]
    {B : SmoothVectorBundle S r ι E} {D : SmoothVectorBundle T k κ H}
    (C : Connection B) (K : Connection D)
    (L : (p : M) → E p →ₗ[ℝ] H (F p))
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    (X : Field S) (hv : HasVelocityWithinAt S c J t (X.val (c t)))
    {v' : TangentSpace T (F (c t))} (hv' : HasVelocityWithinAt T (F ∘ c) J t v')
    (Q : E (c t) →ₗ[ℝ] H (F (c t)))
    (hQ : ∀ z : Section B,
      HasCovariantDerivativeWithinAt K (F ∘ c)
        (fun s => L (c s) (z.val (c s))) J t
        (L (c t) ((C.cov X z).val (c t)) + Q (z.val (c t))))
    {f : (s : ℝ) → E (c s)} {d : E (c t)}
    (hf : HasCovariantDerivativeWithinAt C c f J t d) :
    HasCovariantDerivativeWithinAt K (F ∘ c) (fun s => L (c s) (f s)) J t
      (L (c t) d + Q (f t)) := by
  obtain ⟨U, hU, hp, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame B (c t)
  obtain ⟨α', hα⟩ := exists_coefficients_deriv C ht hf b hp
  obtain ⟨e, he⟩ := ConnectionForms.local_frame_representative B b ⟨c t, hp⟩
  let α := coefficientsAlong b c f
  let E' (j : Fin r) := (C.cov X (e j)).val (c t)
  let z (s : ℝ) := ∑ j : Fin r, α s j • (e j).val (c s)
  have hz : ∀ᶠ s in 𝓝[J] t, z s = f s := by
    have he' : ∀ᶠ p in 𝓝 (c t), ∀ j, (e j).val p =
        SmoothManifolds.SectionExtension.totalSection (b.section_ j) p :=
      Filter.eventually_all.mpr he
    have hec : ∀ᶠ s in 𝓝[J] t, ∀ j, (e j).val (c s) =
        SmoothManifolds.SectionExtension.totalSection (b.section_ j) (c s) := hv.1 he'
    filter_upwards [hv.1 (hU.mem_nhds hp), hec] with s hs hes
    have heb (j : Fin r) : (e j).val (c s) = b.basis ⟨c s, hs⟩ j := by
      exact (hes j).trans
        ((SmoothManifolds.SectionExtension.totalSection_of_mem (b.section_ j) (c s) hs).trans
          (b.basis_eq ⟨c s, hs⟩ j).symm)
    simp only [z, α, coefficientsAlong_of_mem b c f s hs, heb]
    exact (b.basis ⟨c s, hs⟩).sum_equivFun (f s)
  let d₀ := ∑ j : Fin r, (α' j • (e j).val (c t) + α t j • E' j)
  have hd₀ : HasCovariantDerivativeWithinAt C c z J t d₀ := by
    apply derivative_sum C ht hJ hv
    intro j _
    exact derivative_smul C (derivative_section_field C (e j) X ht hv)
      ((hasDerivWithinAt_pi.mp hα) j)
  have hdd : d = d₀ := covariantDerivative_unique C ht hJ hf (derivative_congr C ht hd₀ hz)
  let d₁ := ∑ j : Fin r,
    (α' j • L (c t) ((e j).val (c t)) +
      α t j • (L (c t) (E' j) + Q ((e j).val (c t))))
  have hd₁ : HasCovariantDerivativeWithinAt K (F ∘ c)
      (fun s => ∑ j : Fin r, α s j • L (c s) ((e j).val (c s))) J t d₁ := by
    apply derivative_sum K ht hJ hv'
    intro j _
    exact derivative_smul K (hQ (e j)) ((hasDerivWithinAt_pi.mp hα) j)
  have hLz : ∀ᶠ s in 𝓝[J] t,
      (∑ j : Fin r, α s j • L (c s) ((e j).val (c s))) = L (c s) (f s) := by
    filter_upwards [hz] with s hs
    simpa only [z, map_sum, map_smul] using congrArg (L (c s)) hs
  have hd₁' : d₁ = L (c t) d + Q (f t) := by
    rw [hdd, ← Filter.Eventually.self_of_nhdsWithin hz ht]
    simp only [d₀, d₁, z, map_sum, map_add, map_smul, smul_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    abel
  rw [← hd₁']
  exact derivative_congr K ht hd₁ hLz

theorem gaussWeingarten_along : GaussWeingartenAlongType.{u} := by
  intro n m a b M N _ _ S T F i g h G C hC
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro c J t ht hJ v hv Y ξ dY dξ hY hξ
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) v
  have hvX : HasVelocityWithinAt S c J t (X.val (c t)) := hX.symm ▸ hv
  have hFV := GaussLemma.velocity_smooth_postcomposition F i.smooth ht hvX
  obtain ⟨hGauss, hWein⟩ := formulaParts G C hC
  let I : (p : M) → NormalFiber i G.ambientMetric p →ₗ[ℝ] TangentSpace T (F p) :=
    fun p => (NormalFiber i G.ambientMetric p).subtype
  let QB := (I (c t)).comp (G.secondFundamental (c t) (X.val (c t)))
  let QA := (-1 : ℝ) • (i.differential (c t)).comp
    ((LinearMap.applyₗ (X.val (c t))).comp (G.shape (c t)))
  have hqa (w : NormalFiber i G.ambientMetric (c t)) :
      QA w = -i.differential (c t) (G.shape (c t) w (X.val (c t))) :=
    (GaussWeingarten.tangent_neg_as_smul (F (c t)) _).symm
  have hsec (z : Section (ambientBundle i).space.bundle) :
      HasCovariantDerivativeWithinAt G.ambientLeviCivita (F ∘ c)
        (fun s => z.val (c s)) J t ((G.ambientConnection.cov X z).val (c t)) := by
    rw [← ConnectionForms.pointDerivative_global (ambientBundle i).space.bundle
      G.ambientConnection z (c t) X]
    exact GaussLemma.pullback_section_curve_derivative (tangentBundle T)
      G.ambientLeviCivita F i.smooth (ambientBundle i) G.ambientConnection
      G.isPullback z c J t ht hJ _ hvX
  have hTan := derivative_map (F := F) C G.ambientLeviCivita i.differential ht hJ X hvX hFV QB
    (fun z => by
      have hz := hsec (tangentLift (i := i) z)
      rw [hGauss] at hz
      exact hz) hY
  have hNor := derivative_map (F := F) G.normalConnection G.ambientLeviCivita I ht hJ X hvX hFV QA
    (fun z => by
      have hz := hsec (normalLift G z)
      rw [hWein] at hz
      erw [hqa (z.val (c t)), add_comm]
      exact hz) hξ
  have hadd := derivative_add G.ambientLeviCivita ht hJ hTan hNor
  erw [hqa (ξ t)] at hadd
  dsimp only [QB, I, LinearMap.comp_apply, Submodule.subtype_apply] at hadd
  erw [hX] at hadd
  convert hadd using 1
  erw [map_tangent_sub]
  abel

end Curves

end Geo0702.Immersion.ImmersionGeometry
