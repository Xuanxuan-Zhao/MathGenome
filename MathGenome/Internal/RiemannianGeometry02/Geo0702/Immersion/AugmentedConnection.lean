import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AugmentedConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FundamentalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Immersion.AugmentedConnection

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleMetricData SmoothManifolds.SectionExtensionData SmoothManifolds.FrameData
open P202.ConnectionData P202.MetricData
open P202.Geometry.ConnectionForms (section_ext section_add_apply section_smul_apply
  mulSection_apply)
open P202.Geometry.InducedConnections (act_add_field act_smul_field act_mul_field)
open Specs.Geo0702.Immersion.AugmentedConnection (RealLine AugmentedBundle)
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Filter
open scoped Topology

universe u v w

abbrev pairing := @Specs.Geo0702.Immersion.AugmentedConnection.pairingValue
abbrev IsAugmentedConnection :=
  @Specs.Geo0702.Immersion.AugmentedConnection.connectionFormulaValue
abbrev IsAdaptedAugmentedConnection :=
  @Specs.Geo0702.Immersion.AugmentedConnection.adaptedFormulaValue

private theorem realLine_exists {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) : Nonempty (RealLine S) := by
  let e : ℝ ≃ₗ[ℝ] Euclidean 1 := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let P : SmoothManifolds.BundleOperations.CoordinatePresentation S 1 Unit (fun _ => ℝ) :=
    { domain := fun _ => Set.univ
      isOpen_domain := fun _ => isOpen_univ
      covers := fun p => ⟨(), Set.mem_univ p⟩
      coord := fun _ _ _ => e
      transition := fun _ _ _ => ContinuousLinearMap.id ℝ _
      transition_eq := fun _ _ _ _ _ x => (e.apply_symm_apply x).symm
      smooth := fun _ _ p _ _ => VectorSmoothAt.const _ _ p }
  obtain ⟨L, hbase, hcoord⟩ := P.exists_bundle
  letI := L.topology
  refine ⟨⟨L, hbase (), fun p x => ?_⟩⟩
  rw [hcoord () p (Set.mem_univ p)]
  rfl

theorem bundle_exists : Specs.Geo0702.Immersion.AugmentedConnection.BundleExists.{u,v,w} := by
  intro n r a M _ S ι F _ _ _ V
  obtain ⟨L⟩ := realLine_exists S
  letI := L.space.topology
  obtain ⟨W⟩ := SmoothManifolds.BundleOperations.exists_directSum V L.space.bundle
  exact ⟨⟨L, W⟩⟩

section Pairing

variable {F : Type w} [AddCommGroup F] [Module ℝ F]

@[simp] theorem pairing_apply (g : LinearMap.BilinForm ℝ F) (c : ℝ) (x y : F × ℝ) :
    pairing g c x y = g x.1 y.1 + x.2 * y.2 / c := by
  change g x.1 y.1 + c⁻¹ * (x.2 * y.2) = _
  rw [div_eq_mul_inv, mul_comm c⁻¹]

theorem pairing_symmetric : Specs.Geo0702.Immersion.AugmentedConnection.PairingSymmetric.{w} := by
  intro F _ _ g c hg x y
  simp only [pairing_apply, hg x.1 y.1, mul_comm x.2 y.2]

theorem pairing_nondegenerate :
    Specs.Geo0702.Immersion.AugmentedConnection.PairingNondegenerate.{w} := by
  intro F _ _ g c hc hg
  constructor
  · intro x hx
    have h₁ : x.1 = 0 := by
      by_contra h
      have hr := hx (x.1, 0)
      simp at hr
      exact (ne_of_gt (hg x.1 h)) hr
    have h₂ : x.2 = 0 := by
      have hr : x.2 / c = 0 := by simpa using hx (0, 1)
      exact (div_eq_zero_iff.mp hr).resolve_right hc
    exact Prod.ext h₁ h₂
  · intro x hx
    have h₁ : x.1 = 0 := by
      by_contra h
      have hr := hx (x.1, 0)
      simp at hr
      exact (ne_of_gt (hg x.1 h)) hr
    have h₂ : x.2 = 0 := by
      have hr : x.2 / c = 0 := by simpa using hx (0, 1)
      exact (div_eq_zero_iff.mp hr).resolve_right hc
    exact Prod.ext h₁ h₂

end Pairing

section Bundle

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
  {V : SmoothVectorBundle S r ι F}

def bundle (V : SmoothVectorBundle S r ι F) : AugmentedBundle V :=
  Classical.choice (bundle_exists V)

variable (W : AugmentedBundle V)

abbrev space : BundleSpace S (r + 1) (ι × Unit) (fun p => F p × ℝ) :=
  letI := W.line.space.topology
  W.sum.space

abbrev AugmentedSection := letI := (space W).topology; Section (space W).bundle
abbrev AugmentedCovariantDerivative := letI := (space W).topology; Connection (space W).bundle

private theorem mem_augmentedChart (i : ι) {p : M} (hp : p ∈ V.baseSet i) :
    letI := (space W).topology
    p ∈ (space W).bundle.baseSet (i, ()) := by
  letI := W.line.space.topology
  letI := (space W).topology
  rw [W.sum.baseSet (i, ()), W.line.baseSet]
  exact ⟨hp, Set.mem_univ p⟩

private theorem open_augmentedChart (i : ι × Unit) :
    letI := (space W).topology
    IsOpen ((space W).bundle.baseSet i) := by
  letI := (space W).topology
  exact (space W).bundle.trivialization_baseSet i ▸
    ((space W).bundle.trivialization i).open_baseSet

/-- A smooth section of the augmentation given its two smooth components. -/
def pairSection (s : Section V) (b : GlobalSmooth S) : AugmentedSection W := by
  letI := W.line.space.topology
  letI := (space W).topology
  refine ⟨fun p => (s.val p, b.val p), fun p => ?_⟩
  obtain ⟨i, hi⟩ := V.covers p
  have hp := mem_augmentedChart W i hi
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates (space W).bundle (i, ()) hp
  apply VectorSmoothAt.pi
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have hs := SmoothManifolds.SectionExtension.coordinates_smoothAt V i hi (s.property p)
    apply (hs.postcomp (ContinuousLinearMap.proj l).contDiff).congr
    filter_upwards [(open_augmentedChart W (i, ())).mem_nhds hp] with q hq
    exact (W.sum.coordinates_left (i, ()) q hq (s.val q, b.val q) l).symm
  · have hl : l = 0 := Subsingleton.elim _ _
    subst l
    have hb := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp b.property p
    have hb' : VectorSmoothAt S.smoothStructure.val b.val p :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hb
    apply hb'.congr
    filter_upwards [(open_augmentedChart W (i, ())).mem_nhds hp] with q hq
    exact ((W.sum.coordinates_right (i, ()) q hq (s.val q, b.val q) 0).trans
      (W.line.coordinates q (b.val q))).symm

/-- Projection to the original bundle. -/
def basePart (t : AugmentedSection W) : Section V := by
  letI := W.line.space.topology
  letI := (space W).topology
  refine ⟨fun p => (t.val p).1, fun p => ?_⟩
  obtain ⟨i, hi⟩ := V.covers p
  have hp := mem_augmentedChart W i hi
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates V i hi
  apply VectorSmoothAt.pi
  intro l
  have ht := SmoothManifolds.SectionExtension.coordinates_smoothAt
    (space W).bundle (i, ()) hp (t.property p)
  apply (ht.postcomp (ContinuousLinearMap.proj (Fin.castAdd 1 l)).contDiff).congr
  filter_upwards [(open_augmentedChart W (i, ())).mem_nhds hp] with q hq
  exact W.sum.coordinates_left (i, ()) q hq (t.val q) l

/-- Projection to the standard scalar coordinate. -/
def scalarPart (t : AugmentedSection W) : GlobalSmooth S := by
  letI := W.line.space.topology
  letI := (space W).topology
  refine ⟨fun p => (t.val p).2, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr ?_⟩
  intro p
  obtain ⟨i, hi⟩ := V.covers p
  have hp := mem_augmentedChart W i hi
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  have ht := SmoothManifolds.SectionExtension.coordinates_smoothAt
    (space W).bundle (i, ()) hp (t.property p)
  apply (ht.postcomp (ContinuousLinearMap.proj (Fin.natAdd r (0 : Fin 1))).contDiff).congr
  filter_upwards [(open_augmentedChart W (i, ())).mem_nhds hp] with q hq
  exact (W.sum.coordinates_right (i, ()) q hq (t.val q) 0).trans
    (W.line.coordinates q (t.val q).2)

@[simp] theorem pairSection_val (s : Section V) (b : GlobalSmooth S) (p : M) :
    (pairSection W s b).val p = (s.val p, b.val p) := rfl

@[simp] theorem basePart_val (t : AugmentedSection W) (p : M) :
    (basePart W t).val p = (t.val p).1 := rfl

@[simp] theorem scalarPart_val (t : AugmentedSection W) (p : M) :
    (scalarPart W t).val p = (t.val p).2 := rfl

private def metricPair (g : SmoothFiberMetric V) (s t : Section V) : GlobalSmooth S :=
  ⟨fun p => g.form p (s.val p) (t.val p),
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr fun p =>
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (P202.Geometry.TorsionAndMetric.metricPairing_smooth V g s t p)⟩

theorem pairing_smooth : Specs.Geo0702.Immersion.AugmentedConnection.PairingSmooth.{u,v,w} := by
  intro n r a M _ S ι F _ _ _ V W g c
  letI := (space W).topology
  intro i j k p hp
  let B := (space W).bundle
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
  obtain ⟨e, he⟩ := P202.Geometry.ConnectionForms.local_frame_representative B b ⟨p, hp⟩
  let f := metricPair g (basePart W (e j)) (basePart W (e k)) +
    scalarPart W (e j) * scalarPart W (e k) * algebraMap ℝ (GlobalSmooth S) c⁻¹
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p
  have hf' : VectorSmoothAt S.smoothStructure.val f.val p :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf
  apply hf'.congr
  filter_upwards [(open_augmentedChart W i).mem_nhds hp, he j, he k] with q hq hj hk
  have column (l : Fin (r+1)) :
      b.section_ l ⟨q, hq⟩ = (B.trivialization i).symm q (Pi.single l 1) := by
    change ((Pi.basisFun ℝ (Fin (r+1))).map (B.fiberCoordinates i q hq).symm) l = _
    simp only [Module.Basis.map_apply, Pi.basisFun_apply,
      SmoothVectorBundle.fiberCoordinates_symm_apply]
  rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq, column j] at hj
  rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq, column k] at hk
  rw [pairing_apply, ← hj, ← hk, div_eq_mul_inv]
  rfl

section Connection

variable (g : SmoothFiberMetric V) (D : Connection V) (θ : Field S →ₗ[ℝ] Section V)
  (c : ℝ)

private theorem basePart_add (s t : AugmentedSection W) :
    basePart W (s + t) = basePart W s + basePart W t :=
  section_ext fun _ => rfl

private theorem basePart_smul (d : ℝ) (s : AugmentedSection W) :
    basePart W (d • s) = d • basePart W s :=
  section_ext fun _ => rfl

private theorem basePart_mul (f : GlobalSmooth S) (s : AugmentedSection W) :
    letI := (space W).topology
    basePart W (mulSection f s) = mulSection f (basePart W s) :=
  section_ext fun _ => rfl

private theorem scalarPart_add (s t : AugmentedSection W) :
    scalarPart W (s + t) = scalarPart W s + scalarPart W t :=
  Subtype.ext rfl

private theorem scalarPart_smul (d : ℝ) (s : AugmentedSection W) :
    scalarPart W (d • s) = d • scalarPart W s :=
  Subtype.ext rfl

private theorem scalarPart_mul (f : GlobalSmooth S) (s : AugmentedSection W) :
    letI := (space W).topology
    scalarPart W (mulSection f s) = f * scalarPart W s :=
  Subtype.ext rfl

private theorem act_smul (X : Field S) (d : ℝ) (b : GlobalSmooth S) (p : M) :
    (act S X (d • b)).val p = d * (act S X b).val p :=
  congrArg (fun z : GlobalSmooth S => z.val p) ((act S X).toLinearMap.map_smul d b)

private theorem act_product (X : Field S) (f b : GlobalSmooth S) (p : M) :
    (act S X (f * b)).val p =
      f.val p * (act S X b).val p + b.val p * (act S X f).val p :=
  congrArg (fun z : GlobalSmooth S => z.val p) ((act S X).leibniz f b)

private def cov (X : Field S) (t : AugmentedSection W) : AugmentedSection W :=
  pairSection W (D.cov X (basePart W t) + mulSection (scalarPart W t) (θ X))
    (act S X (scalarPart W t) - algebraMap ℝ (GlobalSmooth S) c *
      metricPair g (θ X) (basePart W t))

private theorem cov_val (X : Field S) (t : AugmentedSection W) (p : M) :
    (cov W g D θ c X t).val p =
      ((D.cov X (basePart W t)).val p + (scalarPart W t).val p • (θ X).val p,
        (act S X (scalarPart W t)).val p - c * g.form p ((θ X).val p) ((basePart W t).val p)) :=
  rfl

private theorem smooth_add_apply (f b : GlobalSmooth S) (p : M) :
    (f + b).val p = f.val p + b.val p := rfl

private theorem smooth_mul_apply (f b : GlobalSmooth S) (p : M) :
    (f * b).val p = f.val p * b.val p := rfl

private theorem smooth_smul_apply (d : ℝ) (b : GlobalSmooth S) (p : M) :
    (d • b).val p = d * b.val p := rfl

/-- The augmented connection constructed on smooth sections of the sum atlas. -/
def augmentedConnection
    (hθ : ∀ (f : GlobalSmooth S) (X : Field S), θ (mulSection f X) = mulSection f (θ X)) :
    AugmentedCovariantDerivative W := by
  letI := (space W).topology
  refine
    { cov := LinearMap.mk₂ ℝ (cov W g D θ c) ?_ ?_ ?_ ?_
      linear_field := ?_
      leibniz := ?_ }
  · intro X Y t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [cov_val, map_add, LinearMap.add_apply, section_add_apply, Prod.fst_add,
        smul_add]
      abel
    · simp only [cov_val, act_add_field, smooth_add_apply, map_add, LinearMap.add_apply,
        section_add_apply, Prod.snd_add]
      ring
  · intro d X t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [cov_val, map_smul, LinearMap.smul_apply, section_smul_apply, Prod.smul_fst,
        smul_add, smul_smul, mul_comm d]
    · simp only [cov_val, act_smul_field, smooth_smul_apply, map_smul, LinearMap.smul_apply,
        section_smul_apply, Prod.smul_snd, smul_eq_mul]
      ring
  · intro X s t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [cov_val, basePart_add, scalarPart_add, map_add, section_add_apply, Prod.fst_add,
        smooth_add_apply, add_smul]
      abel
    · simp only [cov_val, basePart_add, scalarPart_add, section_add_apply, Prod.snd_add, smooth_add_apply,
        map_add]
      ring
  · intro d X t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [cov_val, basePart_smul, scalarPart_smul, map_smul, section_smul_apply,
        Prod.smul_fst, smooth_smul_apply, smul_add, smul_smul]
    · simp only [cov_val, basePart_smul, scalarPart_smul, section_smul_apply,
        Prod.smul_snd, act_smul, map_smul, smul_eq_mul]
      ring
  · intro f X t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [LinearMap.mk₂_apply, cov_val, D.linear_field, hθ, mulSection_apply, smul_add,
        Prod.smul_fst, smul_smul, mul_comm (f.val p)]
    · simp only [LinearMap.mk₂_apply, cov_val, act_mul_field, smooth_mul_apply, hθ,
        mulSection_apply, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
  · intro X f t
    apply section_ext
    intro p
    apply Prod.ext
    · simp only [LinearMap.mk₂_apply, cov_val, basePart_mul, scalarPart_mul, D.leibniz,
        section_add_apply, mulSection_apply, smooth_mul_apply, Prod.fst_add, Prod.smul_fst,
        smul_add, smul_smul, basePart_val]
      abel
    · simp only [LinearMap.mk₂_apply, cov_val, basePart_mul, scalarPart_mul, act_product,
        section_add_apply, mulSection_apply, Prod.snd_add, Prod.smul_snd, map_smul, smul_eq_mul, scalarPart_val]
      ring

theorem augmentedConnection_apply
    (hθ : ∀ (f : GlobalSmooth S) (X : Field S), θ (mulSection f X) = mulSection f (θ X))
    (X : Field S) (t : AugmentedSection W) (p : M) :
    letI := (space W).topology
    ((augmentedConnection W g D θ c hθ).cov X t).val p =
      ((D.cov X (basePart W t)).val p + (scalarPart W t).val p • (θ X).val p,
        (act S X (scalarPart W t)).val p - c * g.form p ((θ X).val p) ((basePart W t).val p)) :=
  cov_val W g D θ c X t p

theorem augmentedConnection_formula
    (hθ : ∀ (f : GlobalSmooth S) (X : Field S), θ (mulSection f X) = mulSection f (θ X)) :
    IsAugmentedConnection W g D θ c (augmentedConnection W g D θ c hθ) := by
  intro X s b t ht p
  have hs : basePart W t = s := section_ext fun q => congrArg Prod.fst (ht q)
  have hb : scalarPart W t = b := Subtype.ext (funext fun q => congrArg Prod.snd (ht q))
  change (cov W g D θ c X t).val p = _
  rw [cov_val, hs, hb]

theorem connection_exists_unique :
    Specs.Geo0702.Immersion.AugmentedConnection.ConnectionExistsUnique.{u,v,w} := by
  intro n r a M _ S ι F _ _ _ V W g D θ hθ c _
  letI := (space W).topology
  refine ⟨augmentedConnection W g D θ c hθ, augmentedConnection_formula W g D θ c hθ, ?_⟩
  intro K hK
  have cov_injective : Function.Injective (fun L : AugmentedCovariantDerivative W => L.cov) := by
    intro J L h
    cases J
    cases L
    cases h
    rfl
  apply cov_injective
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro t
  apply section_ext
  intro p
  exact (hK X (basePart W t) (scalarPart W t) t (fun _ => rfl) p).trans
    (augmentedConnection_formula W g D θ c hθ X (basePart W t) (scalarPart W t) t
      (fun _ => rfl) p).symm

end Connection
end Bundle

section FundamentalData

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

def thetaSection (V : FundamentalData.SumBundle B) :
    letI := V.space.topology
    Field S →ₗ[ℝ] Section V.space.bundle := by
  letI := V.space.topology
  refine { toFun := fun X => FundamentalData.pairSection V X 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro X Y
    exact section_ext fun _ => Prod.ext rfl (zero_add _).symm
  · intro c X
    exact section_ext fun _ => Prod.ext rfl (smul_zero _).symm

@[simp] theorem thetaSection_val (V : FundamentalData.SumBundle B) (X : Field S) (p : M) :
    letI := V.space.topology
    (thetaSection V X).val p = FundamentalData.theta p (X.val p) := rfl

theorem thetaSection_mul (V : FundamentalData.SumBundle B) (f : GlobalSmooth S) (X : Field S) :
    letI := V.space.topology
    thetaSection V (mulSection f X) = mulSection f (thetaSection V X) := by
  letI := V.space.topology
  exact section_ext fun _ => Prod.ext rfl (smul_zero _).symm

/-- The augmented connection for the tangent-normal sum and its prescribed inclusion. -/
def adaptedAugmentedConnection (V : FundamentalData.SumBundle B) (g : RiemannianMetric S)
    (N : NormalData B) :
    letI := V.space.topology
    (W : AugmentedBundle V.space.bundle) → Connection V.space.bundle → ℝ →
      AugmentedCovariantDerivative W := by
  letI := V.space.topology
  intro W D c
  exact augmentedConnection W (FundamentalData.sumMetric V g N) D
    (thetaSection V) c (thetaSection_mul V)

theorem adaptedAugmentedConnection_formula (V : FundamentalData.SumBundle B)
    (g : RiemannianMetric S) (N : NormalData B) :
    letI := V.space.topology
    ∀ (W : AugmentedBundle V.space.bundle) (D : Connection V.space.bundle) (c : ℝ),
      IsAdaptedAugmentedConnection V g N W D c (adaptedAugmentedConnection V g N W D c) := by
  letI := V.space.topology
  intro W D c
  exact augmentedConnection_formula W (FundamentalData.sumMetric V g N) D
    (thetaSection V) c (thetaSection_mul V)

theorem adapted_connection_exists_unique :
    Specs.Geo0702.Immersion.AugmentedConnection.AdaptedConnectionExistsUnique.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B V g N
  letI := V.space.topology
  intro W D c hc
  exact connection_exists_unique W (FundamentalData.sumMetric V g N) D
    (thetaSection V) (thetaSection_mul V) c hc

end FundamentalData

end Geo0702.Immersion.AugmentedConnection
