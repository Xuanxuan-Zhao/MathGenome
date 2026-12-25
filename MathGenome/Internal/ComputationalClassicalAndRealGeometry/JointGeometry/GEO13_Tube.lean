import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Tube
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace JointGeometry.Tube

open Specs.JointGeometry.GEO13_Tube
open JointGeometry.Smooth (Manifold)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.EmbeddedData SmoothManifolds.EuclideanTubularData
  SmoothManifolds.MapClassData SmoothManifolds.FiniteRegularityData
open SmoothManifolds.EuclideanTubular SmoothManifolds.EuclideanTubular.NormalFrames
open Set Filter Topology
open scoped ContDiff

noncomputable section

variable {n q : ℕ} {Q : Set (Euclidean q)}
  (S : Manifold n .euclidean Q) (T : Manifold q .euclidean (Euclidean q))

private def squareLength (v : Euclidean q) : ℝ := dotProduct v v

private theorem contDiff_squareLength : ContDiff ℝ (⊤ : ℕ∞) (squareLength (q := q)) := by
  unfold squareLength dotProduct
  exact ContDiff.sum fun i _ =>
    (contDiff_apply ℝ (fun _ : Fin q => ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin q => ℝ) i)

private theorem norm_sq_le_squareLength (v : Euclidean q) : ‖v‖ ^ 2 ≤ squareLength v := by
  have h (i : Fin q) : (v i) ^ 2 ≤ squareLength v := by
    simpa [squareLength, dotProduct, pow_two] using
      (Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin q => v i * v i)
        (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
  have hn : 0 ≤ squareLength v := by
    unfold squareLength dotProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have hnorm : ‖v‖ ≤ Real.sqrt (squareLength v) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt hn]
      exact h i
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm |>.trans_eq (Real.sq_sqrt hn)

private theorem uniformDisk_subset (hQ : IsCompact Q)
    {V : Set (NormalTotal S Subtype.val)} (hV : IsOpen V)
    (hzero : ∀ p, normalZero S Subtype.val p ∈ V) :
    ∃ r > 0, normalDisk S r ⊆ V := by
  obtain ⟨A, hA, hAV⟩ := isOpen_induced_iff.mp hV
  have hprod : (univ : Set Q) ×ˢ ({0} : Set (Euclidean q)) ⊆ A := by
    rintro ⟨p, v⟩ ⟨_, hv⟩
    have hv' : v = 0 := hv
    subst v
    have hz := hzero p
    rw [← hAV] at hz
    exact hz
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  obtain ⟨_, B, _, hB, hbase, hBzero, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hA hprod
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB 0 (hBzero (mem_singleton 0))
  refine ⟨r, hr, ?_⟩
  intro z hz
  rw [← hAV]
  apply hAB
  refine ⟨hbase (mem_univ _), hrB ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := norm_sq_le_squareLength z.val.2
  change squareLength z.val.2 < r ^ 2 at hz
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (hsq.trans_lt hz)

private theorem isOpen_normalDisk (r : ℝ) : IsOpen (normalDisk S r) :=
  isOpen_lt (contDiff_squareLength.continuous.comp
    (continuous_snd.comp continuous_subtype_val)) continuous_const

private def projector (p : Q) : Euclidean q →L[ℝ] Euclidean q :=
  ((normalFiber S Subtype.val p).projection (ambientTangent S Subtype.val p)
    (isCompl_dotOrthogonal (ambientTangent S Subtype.val p)).symm).toContinuousLinearMap

private theorem projector_mem (p : Q) (v : Euclidean q) :
    projector S p v ∈ normalFiber S Subtype.val p :=
  Submodule.projection_apply_mem _ _

private theorem projector_eq_zero (p : Q) (v : Euclidean q)
    (hv : v ∈ ambientTangent S Subtype.val p) : projector S p v = 0 :=
  Submodule.projection_apply_right _ ⟨v, hv⟩

private theorem projector_eq_self (p : Q) (v : Euclidean q)
    (hv : v ∈ normalFiber S Subtype.val p) : projector S p v = v :=
  Submodule.projection_apply_left _ ⟨v, hv⟩

/-- The tangent Gram operator is invertible when the chart derivative is injective. -/
private theorem gram_invertible (D : Euclidean n →L[ℝ] Euclidean q)
    (hD : Function.Injective D) : ((transpose n q D).comp D).IsInvertible := by
  let A := (transpose n q D).comp D
  have hker : ∀ u, A u = 0 → u = 0 := by
    intro u hu
    apply hD
    have he : dotProduct (D u) (D u) = 0 := by
      rw [← dot_transpose n q D (D u) u]
      change dotProduct (A u) u = 0
      simp [hu]
    simpa using dotProduct_self_eq_zero.mp he
  have hinj : Function.Injective A := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  have hbij : Function.Bijective A :=
    ⟨hinj, A.toLinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

private theorem gram_projector_eq (p : Q) (D : Euclidean n →L[ℝ] Euclidean q)
    (hD : Function.Injective D)
    (hR : LinearMap.range D.toLinearMap = ambientTangent S Subtype.val p)
    (v : Euclidean q) :
    v - D (((transpose n q D).comp D).inverse (transpose n q D v)) = projector S p v := by
  let A := (transpose n q D).comp D
  let u := A.inverse (transpose n q D v)
  have hnormal : v - D u ∈ normalFiber S Subtype.val p := by
    intro w hw
    change w ∈ ambientTangent S Subtype.val p at hw
    rw [← hR] at hw
    obtain ⟨a, rfl⟩ := hw
    change dotProduct (v - D u) (D a) = 0
    rw [sub_dotProduct, ← dot_transpose n q D v a, ← dot_transpose n q D (D u) a]
    change dotProduct (transpose n q D v) a - dotProduct (A u) a = 0
    rw [(gram_invertible D hD).self_apply_inverse, sub_self]
  have htangent : D u ∈ ambientTangent S Subtype.val p := hR ▸ ⟨u, rfl⟩
  change v - D u = projector S p v
  rw [← projector_eq_self S p _ hnormal, map_sub, projector_eq_zero S p _ htangent, sub_zero]

private theorem smooth_projector (hT : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding S T Subtype.val) : IsNormalProjector S (projector S) := by
  refine ⟨projector_mem S, projector_eq_zero S, projector_eq_self S, ?_⟩
  intro v p
  let e := tangentChart S p
  have he : e ∈ S.smoothStructure.val := tangentChart_mem S p
  have hp : p ∈ e.source := mem_tangentChart_source S p
  have hf : LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e y).val)
      (Subtype.val : Q → Euclidean q) p :=
    (hj.1 p).2 e he (euclideanChart q) hT hp (mem_univ _)
  obtain ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, _, hDeq⟩ :=
    coordinateDerivative_local_extension e Subtype.val p hp hf
  let D := fderiv ℝ F
  let A := fun x => (transpose n q (D x)).comp (D x)
  let O := {x ∈ U | (A x).IsInvertible}
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) D U := hF.fderiv_of_isOpen hU (by simp)
  have hDt : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => transpose n q (D x)) U :=
    (contDiff_transpose n q _).comp_contDiffOn hD
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A U := hDt.clm_comp hD
  have hO : IsOpen O := by
    change IsOpen (U ∩ A ⁻¹' {a | a.IsInvertible})
    exact hA.continuousOn.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hinj (y : Q) (hy : y ∈ V) : Function.Injective (D (e y).val) := by
    have hj1 := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) hj.1
    have heq : coordinateDerivative e Subtype.val y = D (e y).val := hDeq hy
    rw [← heq]
    exact (SmoothManifolds.MapClasses.chart_invariants S T Subtype.val hj1 y e
      (euclideanChart q) he hT (hVe hy) (mem_univ _)).2.1.mp (hj.2.2.1 y)
  have hcoord (y : Q) (hy : y ∈ V) : (e y).val ∈ O :=
    ⟨hVU hy, gram_invertible _ (hinj y hy)⟩
  let G := fun x => v - D x ((A x).inverse (transpose n q (D x) v))
  have hAi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x).inverse) O := by
    intro x hx
    exact hx.2.contDiffAt_map_inverse.comp_contDiffWithinAt x (hA.mono inter_subset_left x hx)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G O :=
    contDiffOn_const.sub ((hD.mono inter_subset_left).clm_apply
      (hAi.clm_apply ((hDt.mono inter_subset_left).clm_apply contDiffOn_const)))
  have hGerm : (fun y : Q => G (e y).val) =ᶠ[𝓝 p] (fun y => projector S y v) := by
    filter_upwards [hV.mem_nhds hpV] with y hy
    have hR : LinearMap.range (D (e y).val).toLinearMap = ambientTangent S Subtype.val y := by
      rw [ambientTangent_eq_chart S Subtype.val T hT hj.1 y e he (hVe hy)]
      have heq : coordinateDerivative e Subtype.val y = D (e y).val := hDeq hy
      rw [← heq]
      rfl
    exact gram_projector_eq S y _ (hinj y hy) hR v
  have hcont : ContinuousAt (fun y : Q => (e y).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  exact toEuclideanAt_of_oneChart _ S.smoothStructure.property.1 e he _ p hp
    (((hG.contDiffAt (hO.mem_nhds (hcoord p hpV))).continuousAt.comp
      (f := fun y : Q => (e y).val) hcont).congr hGerm)
    ⟨O, hO, hcoord p hpV, G, hG, hGerm⟩

private theorem projectorRank (hT : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding S T Subtype.val) (p : Q) :
    Module.finrank ℝ (LinearMap.range (projector S p).toLinearMap) = q - n := by
  have hr : LinearMap.range (projector S p).toLinearMap = normalFiber S Subtype.val p := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact projector_mem S p v
    · intro v hv
      exact ⟨v, projector_eq_self S p v hv⟩
  rw [hr]
  exact normalFiber_finrank S Subtype.val T hT hj p

private theorem openInclusion {k : ℕ} {X : Type} [TopologicalSpace X]
    (M : Manifold k .euclidean X) {W D : Set X} (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) :
    ManifoldSmooth (openSubsetAtlas M.smoothStructure.val D hD)
      (openSubsetAtlas M.smoothStructure.val W hW) (fun x : D => (⟨x.val, hDW x.property⟩ : W)) := by
  apply smooth_to_openSubset
  exact (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ id D hD).mp
    (fun x _ => SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ M.smoothStructure.property.1 x)

private theorem ambientBaseExtension (hT : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothMap S T Subtype.val) (U : UniformTube S T) :
    ∃ F : Euclidean q → Euclidean q, ContDiffOn ℝ (⊤ : ℕ∞) F U.neighborhood ∧
      ∀ x : U.neighborhood, F x.val = (U.base x).val := by
  classical
  let F := fun x => if hx : x ∈ U.neighborhood then (U.base ⟨x, hx⟩).val else x
  have hF : ∀ x : U.neighborhood, F x.val = (U.base x).val := fun x => dite_eq_left x.property
  refine ⟨F, ?_, hF⟩
  have hl := ambient_extension_of_smooth T hT U.neighborhood U.openNeighborhood
    (fun x => (U.base x).val)
    (SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      S.smoothStructure.property.1.1 _ Subtype.val U.smoothBase hj)
  intro x hx
  obtain ⟨V, hV, hxV, G, hG, hGerm⟩ := hl ⟨x, hx⟩
  have heq : G =ᶠ[𝓝 x] F := by
    filter_upwards [(hV.inter U.openNeighborhood).mem_nhds ⟨hxV, hx⟩] with y hy
    exact (hGerm ⟨y, hy.2⟩ hy.1).trans (hF ⟨y, hy.2⟩).symm
  exact ((hG.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq heq.symm).contDiffWithinAt

private theorem normal_of_minimum (hT : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothMap S T Subtype.val) (x : Euclidean q) (p : Q)
    (hp : ∀ a : Q, squareLength (x - p.val) ≤ squareLength (x - a.val)) :
    x - p.val ∈ normalFiber S Subtype.val p := by
  let e := tangentChart S p
  have he : e ∈ S.smoothStructure.val := tangentChart_mem S p
  have hpe : p ∈ e.source := mem_tangentChart_source S p
  have hf : LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e y).val)
      (Subtype.val : Q → Euclidean q) p :=
    (hj p).2 e he (euclideanChart q) hT hpe (mem_univ _)
  obtain ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, hFeq, hDeq⟩ :=
    coordinateDerivative_local_extension e Subtype.val p hpe hf
  let c := (e p).val
  let D := fderiv ℝ F c
  have hFc : F c = p.val := hFeq hpV
  have hF' : HasFDerivAt F D c :=
    ((hF.contDiffAt (hU.mem_nhds (hVU hpV))).differentiableAt (by simp)).hasFDerivAt
  let iota : Euclidean n → ModelSpace n .euclidean := fun y => ⟨y, mem_univ _⟩
  have hiota : Continuous iota := continuous_id.subtype_mk _
  have ht : iota c ∈ e.target := e.map_source hpe
  have hpre : ContinuousAt (e.symm ∘ iota) c := (e.symm.continuousAt ht).comp hiota.continuousAt
  have hmin : IsLocalMin (fun y => squareLength (x - F y)) c := by
    have hcV : (e.symm ∘ iota) c ∈ V := by
      change e.symm (e p) ∈ V
      rwa [e.left_inv hpe]
    filter_upwards [hiota.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht),
      hpre.preimage_mem_nhds (hV.mem_nhds hcV)] with y hy hyV
    have hh := hFeq hyV
    change F (e (e.symm (iota y))).val = (e.symm (iota y)).val at hh
    have hey : F y = (e.symm (iota y)).val := by rwa [e.right_inv hy] at hh
    simpa only [hFc, hey] using hp (e.symm (iota y))
  have hpart (i : Fin q) : HasFDerivAt (fun y => x i - F y i)
      (-((ContinuousLinearMap.proj i).comp D)) c := by
    simpa using (((hasFDerivAt_apply i (F c)).comp c hF').const_sub (x i))
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin q)))
    (fun i _ => (hpart i).mul (hpart i))
  have hfun : (∑ i : Fin q, (fun y => x i - F y i) * (fun y => x i - F y i)) =
      (fun y => squareLength (x - F y)) := by
    funext y
    simp [Finset.sum_apply, squareLength, dotProduct]
  rw [hfun] at hsum
  have hsumzero := hsum.fderiv.symm.trans hmin.fderiv_eq_zero
  intro w hw
  change w ∈ ambientTangent S Subtype.val p at hw
  rw [ambientTangent_eq_chart S Subtype.val T hT hj p e he hpe] at hw
  obtain ⟨a, rfl⟩ := hw
  have ha := congrArg (fun L : Euclidean n →L[ℝ] ℝ => L a) hsumzero
  simp only [sum_apply, add_apply,
    smul_apply, smul_eq_mul, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hFc,
    zero_apply] at ha
  change dotProduct (x - p.val) (coordinateDerivative e Subtype.val p a) = 0
  rw [hDeq hpV]
  change (∑ i, (x i - p.val i) * D a i) = 0
  have hcalc :
      (∑ i, ((x i - p.val i) * -(D a i) + (x i - p.val i) * -(D a i))) =
        (-2 : ℝ) * ∑ i, (x i - p.val i) * D a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcalc] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by norm_num)

private theorem nearestOnDisk (hT : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothMap S T Subtype.val) (hQ : IsCompact Q) {r : ℝ}
    (hinj : InjOn (normalAddition S Subtype.val) (normalDisk S r))
    (z : normalDisk S r) :
    let x := normalAddition S Subtype.val z.val
    let b := z.val.val.1
    (∀ p : Q, squareLength (x - b.val) ≤ squareLength (x - p.val)) ∧
    (∀ p : Q, squareLength (x - b.val) = squareLength (x - p.val) → p = b) := by
  dsimp only
  let x := normalAddition S Subtype.val z.val
  let b := z.val.val.1
  have hxb : x - b.val = z.val.val.2 := by
    change b.val + z.val.val.2 - b.val = z.val.val.2
    abel
  have hsmall : squareLength (x - b.val) < r ^ 2 := hxb.symm ▸ z.property
  have eq_base (p : Q) (hp : ∀ a : Q, squareLength (x - p.val) ≤ squareLength (x - a.val)) :
      p = b := by
    let w : NormalTotal S Subtype.val :=
      ⟨(p, x - p.val), normal_of_minimum S T hT hj x p hp⟩
    have hw : w ∈ normalDisk S r := (hp b).trans_lt hsmall
    have heq : normalAddition S Subtype.val w = x := by
      change p.val + (x - p.val) = x
      abel
    exact congrArg (fun v : NormalTotal S Subtype.val => v.val.1) (hinj hw z.property heq)
  obtain ⟨p, hp, hmin⟩ := hQ.exists_isMinOn ⟨b.val, b.property⟩
    ((contDiff_squareLength.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      (f := fun y => squareLength (x - y)))
  let m : Q := ⟨p, hp⟩
  have hm : ∀ a : Q, squareLength (x - m.val) ≤ squareLength (x - a.val) :=
    fun a => hmin a.property
  have hbase : ∀ a : Q, squareLength (x - b.val) ≤ squareLength (x - a.val) :=
    eq_base m hm ▸ hm
  exact ⟨hbase, fun a ha => eq_base a (fun c => ha ▸ hbase c)⟩

theorem uniformTube : uniformTubeType := by
  intro n q Q S hQ T hT hj
  obtain ⟨N, hN, V, W, hV, hW, e, hzero, _, hadd, _, _, hEinv, _⟩ :=
    SmoothManifolds.EuclideanTubular.euclidean_tubular S T hT Subtype.val hj
  obtain ⟨r, hr, hsub⟩ := uniformDisk_subset S hQ hV hzero
  let D := normalDisk S r
  have hD : IsOpen D := isOpen_normalDisk S r
  let W' := normalAddition S Subtype.val '' D
  have hpre : IsOpen (Subtype.val ⁻¹' D : Set V) := hD.preimage continuous_subtype_val
  have hW'eq : W' = Subtype.val '' (e '' (Subtype.val ⁻¹' D : Set V)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e ⟨z, hsub hz⟩, ⟨⟨z, hsub hz⟩, hz, rfl⟩, hadd ⟨z, hsub hz⟩⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.val, hz, (hadd z).symm⟩
  have hW' : IsOpen W' :=
    hW'eq.symm ▸ hW.isOpenMap_subtype_val _ (e.isOpenMap _ hpre)
  have hWW : W' ⊆ W := by
    rw [hW'eq]
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hinj : InjOn (normalAddition S Subtype.val) D := by
    intro a ha b hb hab
    have h : e ⟨a, hsub ha⟩ = e ⟨b, hsub hb⟩ :=
      Subtype.ext ((hadd ⟨a, hsub ha⟩).trans (hab.trans (hadd ⟨b, hsub hb⟩).symm))
    exact congrArg Subtype.val (e.injective h)
  let add : D → W' := fun z => ⟨normalAddition S Subtype.val z.val, ⟨z.val, z.property, rfl⟩⟩
  let inv : W' → D := fun y =>
    ⟨(e.symm ⟨y.val, hWW y.property⟩).val, by
      obtain ⟨z, hz, hzy⟩ := y.property
      have hez : e ⟨z, hsub hz⟩ = (⟨y.val, hWW y.property⟩ : W) :=
        Subtype.ext ((hadd _).trans hzy)
      rw [← hez, e.symm_apply_apply]
      exact hz⟩
  have haddold (z : D) : (⟨(add z).val, hWW (add z).property⟩ : W) =
      e ⟨z.val, hsub z.property⟩ := Subtype.ext (hadd ⟨z.val, hsub z.property⟩).symm
  have hInvCont : Continuous inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hAddCont : Continuous add := by
    apply Continuous.subtype_mk
    exact (continuous_normalAddition S Subtype.val continuous_subtype_val).comp continuous_subtype_val
  let E : D ≃ₜ W' :=
    { toFun := add
      invFun := inv
      left_inv := fun z => Subtype.ext (by
        change (e.symm ⟨(add z).val, hWW (add z).property⟩).val = z.val
        rw [haddold, e.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        change normalAddition S Subtype.val (e.symm ⟨y.val, hWW y.property⟩).val = y.val
        rw [← hadd, e.apply_symm_apply])
      continuous_toFun := hAddCont
      continuous_invFun := hInvCont }
  have haddE (z : D) : (E z).val = normalAddition S Subtype.val z.val := rfl
  have hzD (p : Q) : normalZero S Subtype.val p ∈ D := by
    change dotProduct (0 : Euclidean q) 0 < r ^ 2
    simpa using (sq_pos_of_pos hr)
  have hbase : Q ⊆ W' := fun x hx => ⟨normalZero S Subtype.val ⟨x, hx⟩, hzD ⟨x, hx⟩,
    by simp [normalAddition, normalZero]⟩
  have hEadd : ManifoldSmooth (openSubsetAtlas N.smoothStructure.val D hD)
      (openSubsetAtlas T.smoothStructure.val W' hW') E :=
    smooth_to_openSubset _ _ _ _ _ E
      ((SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ D hD).mp
        (fun z _ => smooth_normalAddition S Subtype.val T N hT hj.1 hN z))
  have hEInv : ManifoldSmooth (openSubsetAtlas T.smoothStructure.val W' hW')
      (openSubsetAtlas N.smoothStructure.val D hD) E.symm := by
    apply smooth_to_openSubset
    have hWinc := openInclusion T hW hW' hWW
    have hOldInc := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ id V hV).mp
      (fun y _ => SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ N.smoothStructure.property.1 y)
    have hWA := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
      T.smoothStructure.property.1 W hW).1
    have hVA := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
      N.smoothStructure.property.1 V hV).1
    exact SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ hWA _ _ hWinc
      (SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ hVA e.symm _ hEinv hOldInc)
  let base : W' → Q := fun y => (E.symm y).val.val.1
  have hfix (p : Q) : base ⟨p.val, hbase p.property⟩ = p := by
    have heq : E ⟨normalZero S Subtype.val p, hzD p⟩ = ⟨p.val, hbase p.property⟩ := by
      apply Subtype.ext
      rw [haddE]
      simp [normalAddition, normalZero]
    rw [← heq]
    change (E.symm (E ⟨normalZero S Subtype.val p, hzD p⟩)).val.val.1 = p
    rw [E.symm_apply_apply]
    rfl
  have hnearest (x : W') := nearestOnDisk S T hT hj.1 hQ hinj (E.symm x)
  refine ⟨⟨N, hN, r, hr, hD, W', hW', hbase, E, haddE, hEadd, hEInv, base, fun _ => rfl,
    hfix, smooth_tubeRetraction S Subtype.val T N D W' hD hW' E hN.1 hEInv,
    ?_, ?_, projector S, smooth_projector S T hT hj, projectorRank S T hT hj⟩⟩
  · intro x p
    have hx : normalAddition S Subtype.val (E.symm x).val = x.val := by
      rw [← haddE, E.apply_symm_apply]
    simpa only [hx, squareLength] using (hnearest x).1 p
  · intro x p hp
    have hx : normalAddition S Subtype.val (E.symm x).val = x.val := by
      rw [← haddE, E.apply_symm_apply]
    apply (hnearest x).2 p
    simpa only [hx, squareLength] using hp

private theorem productIntervalSmooth {k l : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (ModelChart k .euclidean X)} {B : Set (ModelChart l .euclidean Y)}
    {I : Set ℝ} {f : X → Y} (hf : ManifoldSmooth A B f) :
    ProductIntervalSmooth A B (fun z : X × I => (f z.1, z.2)) := by
  intro p
  refine ⟨((hf p.1).1.comp continuous_fst.continuousAt).prodMk
    continuous_snd.continuousAt, ?_⟩
  intro e he d hd hp hfp
  obtain ⟨O, hO, hpO, F, hF, heq⟩ := (hf p.1).2 e he d hd hp hfp
  refine ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hpO, mem_univ _⟩,
    (fun z => (F z.1, z.2)),
    (hF.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).prodMk contDiff_snd.contDiffOn, ?_⟩
  filter_upwards [heq.comp_tendsto
    (continuous_fst.continuousAt : ContinuousAt Prod.fst p)] with z hz
  exact Prod.ext hz rfl

theorem collarTube : collarTubeType := by
  intro n q Q S T hT U I
  have hz (p : Q) : normalZero S Subtype.val p ∈ normalDisk S U.radius := by
    change dotProduct (0 : Euclidean q) 0 < U.radius ^ 2
    simpa using sq_pos_of_pos U.positive
  have hzero : ManifoldSmooth S.smoothStructure.val
      (openSubsetAtlas U.normalManifold.smoothStructure.val _ U.openDisk)
      (fun p : Q => (⟨normalZero S Subtype.val p, hz p⟩ : normalDisk S U.radius)) :=
    smooth_to_openSubset _ _ _ _ _ _ U.normalBundle.2.1
  have hinc := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ id
      U.neighborhood U.openNeighborhood).mp
    (fun y _ => SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1 y)
  have hDA := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    U.normalManifold.smoothStructure.property.1 _ U.openDisk).1
  have hWA := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    T.smoothStructure.property.1 _ U.openNeighborhood).1
  have hj : IsSmoothMap S T Subtype.val := by
    have h := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ hDA _ _ hzero
      (SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ hWA U.addition _ U.smoothAddition hinc)
    have heq : (((fun x : U.neighborhood => x.val) ∘ U.addition) ∘
        fun p : Q => (⟨normalZero S Subtype.val p, hz p⟩ : normalDisk S U.radius)) = Subtype.val := by
      funext p
      change (U.addition ⟨normalZero S Subtype.val p, hz p⟩).val = p.val
      rw [U.addition_eq]
      simp [normalAddition, normalZero]
    change ManifoldSmooth S.smoothStructure.val T.smoothStructure.val Subtype.val
    simpa only [id_eq, heq] using h
  obtain ⟨F, hF, hFbase⟩ := ambientBaseExtension S T hT hj U
  refine ⟨U.addition.prodCongr (Homeomorph.refl I), (fun x => (U.base x.1, x.2)),
    (fun x => (F x.1, x.2)), (fun p => (U.projector p).prodMap 0),
    productIntervalSmooth U.smoothAddition, productIntervalSmooth U.smoothInverse,
    productIntervalSmooth U.smoothBase, ?_, fun _ => rfl, ?_, ?_, ?_,
    fun _ _ _ => rfl, ?_⟩
  · intro z
    exact Prod.ext (U.addition_eq z.1) rfl
  · intro p
    exact Prod.ext (U.fixesBase p.1) rfl
  · exact (hF.comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk contDiff_snd.contDiffOn
  · intro x
    exact Prod.ext (hFbase x.1) rfl
  · intro p v t
    constructor
    · intro h
      refine ⟨fun w hw => ?_, ?_⟩
      · simpa using h w hw 0
      · simpa using h 0 (Submodule.zero_mem _) 1
    · rintro ⟨hv, rfl⟩ w hw u
      simp [hv w hw]

end
end JointGeometry.Tube
