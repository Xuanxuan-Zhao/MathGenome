import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SZeroNormal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_6

namespace JointTopology.SphereNormal
open SmoothManifolds BundleData BundleOperationsData
  MetricSplittingData TangentBundleData SphereTorus
  FrameData ConstantRankData Filter Set
open SmoothManifolds.SphereTorusData (squareSum hemisphere omitCoordinate insertRoot)
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem zero : zeroType := by
  intro n S U R
  let := R.space.topology
  exact ZeroNormal.identification R.space.bundle

variable {n : ℕ} {S : Manifold n .euclidean (Sphere n)}
  {T : Manifold (n+1) .euclidean (Euclidean (n+1))}

private theorem radial_deriv (p : Sphere n) :
    fderiv ℝ squareSum p.val p.val = 2 := by
  have hd := (contDiff_squareSum (n+1)).differentiable (by simp) p.val
  have hl : HasDerivAt (fun t : ℝ => t • p.val) p.val 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p.val
  have hh := hd.hasFDerivAt
  rw [← one_smul ℝ p.val] at hh
  have h := hh.comp_hasDerivAt (1 : ℝ) hl
  have he : squareSum ∘ (fun t : ℝ => t • p.val) = fun t : ℝ => t^2 := by
    funext t
    simp only [Function.comp_apply, squareSum, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    rw [show ∑ i, p.val i ^ 2 = 1 from p.property, mul_one]
  rw [he, one_smul] at h
  simpa using h.unique ((hasDerivAt_id' (1 : ℝ)).pow 2)

private theorem transverse {i : Fin (n+1)} {s : Bool} {p : Sphere n}
    (hp : p ∈ hemisphere i s) (v : Euclidean n) (t : ℝ)
    (h : fderiv ℝ (insertRoot i s) (omitCoordinate i p.val) v = t • p.val) :
    v = 0 ∧ t = 0 := by
  let y := omitCoordinate i p.val
  have hu := (isOpen_lt (continuous_squareSum n) (continuous_const (y := (1 : ℝ)))).mem_nhds
    (hemisphere_omit_mem i s p hp)
  have hd := ((contDiffOn_insertRoot i s).contDiffAt hu).differentiableAt (by simp)
  have he : squareSum ∘ insertRoot i s =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with z hz using squareSum_insertRoot i s z hz
  have hq := (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp y ((contDiff_squareSum (n+1)).differentiable (by simp) _) hd,
    fderiv_const_apply] at hq
  have hz := DFunLike.congr_fun hq v
  simp only [ContinuousLinearMap.comp_apply, y, insertRoot_omit i s p hp,
    h, map_smul, radial_deriv, smul_eq_mul, zero_apply] at hz
  have ht : t = 0 := by linarith
  rw [ht, zero_smul] at h
  refine ⟨?_,ht⟩
  funext j
  let P : Euclidean (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (i.succAbove j)
  let Q : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have eq : P ∘ insertRoot i s = Q := by
    funext z
    exact congrFun (omit_insertRoot i s z) j
  have H := P.hasFDerivAt.comp y hd.hasFDerivAt
  rw [eq] at H
  have Hv := DFunLike.congr_fun (H.unique Q.hasFDerivAt) v
  rw [ContinuousLinearMap.comp_apply, show fderiv ℝ (insertRoot i s) y v = 0 from h,
    map_zero] at Hv
  exact Hv.symm

private theorem chart_mem
    (hs : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (hemisphereAtlas n))
    (i : Fin (n+1)) (s : Bool) : hemisphereChart i s ∈ S.smoothStructure.val := by
  rw [hs]
  exact subset_maximalExtension (hemisphereAtlas_isContDiffAtlas n)
    ⟨i,s,hemisphereChart_spec i s⟩

private theorem smooth
    (hs : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (hemisphereAtlas n))
    (hc : fiberChart (n+1) ∈ T.smoothStructure.val) :
    IsSmooth S T Subtype.val := by
  intro p
  obtain ⟨i,s,hp⟩ := hemisphere_cover n p
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 _ p).mpr
  refine ⟨continuous_subtype_val.continuousAt, _, chart_mem hs i s, _,hc,hp,mem_univ _,
    {y | squareSum y < 1}, isOpen_lt (continuous_squareSum n) continuous_const,
    hemisphere_omit_mem i s p hp, _, contDiffOn_insertRoot i s, ?_⟩
  filter_upwards [(isOpen_hemisphere i s).mem_nhds hp] with q hq using insertRoot_omit i s q hq

private theorem independent
    (hs : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (hemisphereAtlas n))
    (hc : fiberChart (n+1) ∈ T.smoothStructure.val)
    (U : TangentBundleStructure S) (W : TangentBundleStructure T)
    (p : Sphere n) (L : TangentSpace S p →ₗ[ℝ] TangentSpace T p.val)
    (hl : DifferentialData.IsDifferential S T Subtype.val p L)
    (v : TangentSpace S p) (t : ℝ)
    (he : W.fiberCoordinates.equiv _ hc p.val (mem_univ _) (L v) = t • p.val) :
    v = 0 ∧ t = 0 := by
  obtain ⟨i,s,hp⟩ := hemisphere_cover n p
  have hm := chart_mem hs i s
  have h := differential_jacobian S T Subtype.val (smooth hs hc) p L hl
    _ _ hm hc hp (mem_univ _) _ _
    (U.fiberCoordinates.isCoordinates _ hm p hp)
    (W.fiberCoordinates.isCoordinates _ hc _ (mem_univ _))
    {y | squareSum y < 1} _ (isOpen_lt (continuous_squareSum n) continuous_const)
    (hemisphere_omit_mem i s p hp) (contDiffOn_insertRoot i s)
    (by filter_upwards [(isOpen_hemisphere i s).mem_nhds hp] with q hq using insertRoot_omit i s q hq) v
  obtain ⟨hv,ht⟩ := transverse hp _ t (h.symm.trans he)
  exact ⟨(U.fiberCoordinates.equiv _ hm p hp).injective (hv.trans (map_zero _).symm), ht⟩

private theorem inj_of_zero {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (d : X →ₗ[ℝ] Y) (h : ∀ x, d x = 0 → x = 0) :
    Function.Injective d := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)

private theorem embedding
    (hs : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (hemisphereAtlas n))
    (hc : fiberChart (n+1) ∈ T.smoothStructure.val) :
    IsSmoothEmbedding S T Subtype.val := by
  have hi := smooth hs hc
  refine ⟨hi, Subtype.val_injective, ?_, Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  intro p
  obtain ⟨U⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨W⟩ := SmoothManifolds.TangentBundle.exists_bundle T
  obtain ⟨L,hl,_⟩ := differential_exists S T Subtype.val hi p
  apply (MapClasses.smooth_tangent_invariants S T Subtype.val hi p L hl).2.1.mpr
  refine inj_of_zero (X := TangentSpace S p) (Y := TangentSpace T p.val) L ?_
  intro v hv
  exact (independent hs hc U W p L hl v 0 (by rw [hv,map_zero,zero_smul])).1

private theorem quotient_bijective {X Y Z : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (d : X →ₗ[ℝ] Y) (r : Z →ₗ[ℝ] Y)
    (h : Function.Bijective (d.coprod r)) :
    Function.Bijective (d.range.mkQ.comp r) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp
      (show d.range.mkQ (r t) = 0 from ht)
    have e : d.coprod r (v,0) = d.coprod r (0,t) := by
      simp [LinearMap.coprod_apply, hv]
    exact (congrArg Prod.snd (h.1 e)).symm
  · intro z
    obtain ⟨y,rfl⟩ := d.range.mkQ_surjective z
    obtain ⟨⟨x,t⟩,rfl⟩ := h.2 y
    have hd : d.range.mkQ (d x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
    exact ⟨t,by rw [LinearMap.coprod_apply, map_add, hd, zero_add]; rfl⟩

private theorem full {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (d : X →ₗ[ℝ] Y) (r : Euclidean 1 →ₗ[ℝ] Y)
    (hd : Module.finrank ℝ X + 1 = Module.finrank ℝ Y)
    (hi : ∀ v t, d v + r t = 0 → v = 0 ∧ t 0 = 0) :
    Function.Bijective (d.coprod r) := by
  have inj : Function.Injective (d.coprod r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v,t⟩ h
    obtain ⟨hv,ht⟩ := hi v t h
    exact Prod.ext hv (funext fun i => (Subsingleton.elim i (0 : Fin 1)) ▸ ht)
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [Module.finrank_prod]
  simpa [Euclidean, ModelData.Euclidean] using hd

private theorem assemble {ι κ : Type} {X Y : Sphere n → Type}
    [∀ p, AddCommGroup (X p)] [∀ p, Module ℝ (X p)]
    [∀ p, AddCommGroup (Y p)] [∀ p, Module ℝ (Y p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) X)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (n+1)) Y)]
    (A : BundleData.SmoothVectorBundle S n ι X)
    (B : BundleData.SmoothVectorBundle S (n+1) κ Y)
    (I : SmoothBundleMorphism A B)
    (H : QuotientData.SmoothQuotient.{0,0,0,0,0} B (fun p => (I.linearMap p).range) n)
    (D : StableNormalDefs.TrivialBundle S 1)
    (W : StableNormalDefs.TrivialBundle S (n+1))
    (j : κ) (hb : ∀ p, p ∈ B.baseSet j)
    (C : ∀ p, Y p ≃ₗ[ℝ] Euclidean (n+1))
    (hC : ∀ p v, (B.trivialization j ⟨p,v⟩).2 = C p v) :
    letI := H.topology
    letI := D.val.topology
    letI := W.val.topology
    ∀ J : SmoothBundleMorphism D.val.bundle B,
    (∀ p, Function.Bijective ((I.linearMap p).coprod (J.linearMap p))) →
    ∃ (f : BundleDefs.Isomorphism D.val.bundle H.bundle)
      (V : DirectSumBundle A D.val.bundle),
    letI := V.space.topology
    ∃ e : BundleDefs.Isomorphism V.space.bundle W.val.bundle,
    ∀ (p : Sphere n) (t : Euclidean 1),
      f.val p t = (I.linearMap p).range.mkQ (J.linearMap p t) ∧
      ∀ v, e.val p (v,t) = C p (I.linearMap p v) + C p (J.linearMap p t) := by
  let := H.topology
  let := D.val.topology
  let := W.val.topology
  intro J bij
  let Q := H.bundle
  let f := fun p => LinearEquiv.ofBijective ((I.linearMap p).range.mkQ.comp (J.linearMap p))
    (quotient_bijective (I.linearMap p) (J.linearMap p) (bij p))
  have hf : IsSmooth D.val.bundle.totalManifold Q.totalManifold
      (fun q => ⟨q.proj, f q.proj q.snd⟩) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ B.totalManifold.smoothStructure.property.1.1
      _ _ J.smooth H.projection_smooth
  obtain ⟨V⟩ := BundleOperations.exists_directSum A D.val.bundle
  let := V.space.topology
  let e := fun p => LinearEquiv.ofBijective ((I.linearMap p).coprod (J.linearMap p)) (bij p)
  have he := MetricSplittings.coprod_smooth A B D.val.bundle I J V
  let E : SmoothBundleIso V.space.bundle B :=
    ⟨e,he,MetricSplittings.inverse_smooth V.space.bundle B e he⟩
  refine ⟨⟨f,NormalSplit.columns D.val.bundle Q ⟨fun p => (f p).toLinearMap,hf⟩,
    NormalSplit.columns Q D.val.bundle ⟨fun p => (f p).symm.toLinearMap,MetricSplittings.inverse_smooth D.val.bundle Q f hf⟩⟩,
    V,NormalSplit.inFrame V.space.bundle B E W j hb C hC,?_⟩
  intro p t
  refine ⟨rfl,?_⟩
  intro v
  change C p (I.linearMap p v + J.linearMap p t) = _
  rw [map_add]

theorem sphere : sphereType := by
  intro n S T hs hT
  have hc : fiberChart (n+1) ∈ T.smoothStructure.val := by
    rw [hT]
    exact subset_maximalExtension (Frames.fiberAtlas_isContDiffAtlas _) (mem_singleton _)
  have hi := embedding hs hc
  refine ⟨hi,BundleOperations.exists_normal S T Subtype.val hi,hc,?_⟩
  intro N
  let := N.sourceRealization.space.topology
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  obtain ⟨D⟩ := NormalSplit.trivial_exists S 1
  obtain ⟨W⟩ := NormalSplit.trivial_exists S (n+1)
  let := D.val.topology
  let := W.val.topology
  let A := N.sourceRealization.space.bundle
  let B := N.pullback.space.bundle
  let j : TangentIndex T := ⟨fiberChart (n+1),hc⟩
  let C := fun p : Sphere n => N.ambientTangent.fiberCoordinates.equiv _ hc p.val (mem_univ _)
  have hj (p : Sphere n) : p.val ∈ N.ambientRealization.space.bundle.baseSet j := by
    rw [N.ambientRealization.baseSet]
    exact mem_univ _
  have hb (p : Sphere n) : p ∈ B.baseSet j := by
    unfold B
    rw [N.pullback.baseSet]
    exact hj p
  have hC (p : Sphere n) (v : TangentSpace T p.val) :
      (B.trivialization j ⟨p,v⟩).2 = C p v :=
    (N.pullback.coordinates j p (hj p) v).trans
      (N.ambientRealization.coordinates j _ (mem_univ _) v)
  let r := fun p : Sphere n => (C p).symm.toLinearMap.comp
    ((LinearMap.proj 0 : Euclidean 1 →ₗ[ℝ] ℝ).smulRight p.val)
  have hr (p : Sphere n) (t : Euclidean 1) : C p (r p t) = t 0 • p.val :=
    (C p).apply_symm_apply _
  have bij (p : Sphere n) : Function.Bijective ((N.differential p).coprod (r p)) := by
    let : FiniteDimensional ℝ (TangentSpace S p) := (tangent_dimension S p).1
    let : FiniteDimensional ℝ (TangentSpace T p.val) := (tangent_dimension T p.val).1
    refine full (X := TangentSpace S p) (Y := TangentSpace T p.val) (N.differential p) (r p) ?_ ?_
    · exact (congrArg (· + 1) (tangent_dimension S p).2).trans (tangent_dimension T p.val).2.symm
    intro v t h
    have he := congrArg (C p) h
    rw [map_add,hr,map_zero] at he
    obtain ⟨hv,ht⟩ := independent hs hc N.sourceTangent N.ambientTangent p
      (N.differential p) (N.isDifferential p) v (-(t 0))
      (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left he)
    exact ⟨hv,neg_eq_zero.mp ht⟩
  have hd (p : Sphere n) : p ∈ D.val.bundle.baseSet () := by rw [D.property.1]; trivial
  have hv (p : Sphere n) : VectorSmoothAt S.smoothStructure.val Subtype.val p :=
    ⟨(hi.1 p).1, fun c h hp => (hi.1 p).2 c h _ hc hp (mem_univ _)⟩
  let J : SmoothBundleMorphism D.val.bundle B := ⟨r, by
    apply MetricSplittings.smooth_of_columns D.val.bundle B r
    intro p
    refine ⟨(),j,hd p,hb p,?_⟩
    intro k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    apply VectorSmoothAt.congr (hv p)
    filter_upwards with x
    have he (w : Euclidean 1) : (D.val.bundle.trivialization ()).symm x w = w := by
      exact (D.property.2 x _).symm.trans
        ((D.val.bundle.fiberCoordinates () x (hd x)).apply_symm_apply w)
    rw [he,hC,hr,Pi.single_eq_same,one_smul]⟩
  let I : SmoothBundleMorphism A B := ⟨N.differential,N.differential_smooth⟩
  obtain ⟨f,V,e,he⟩ := assemble A B I N.quotient D W j hb C hC J bij
  refine ⟨D,W,f,V,e,?_⟩
  intro p t
  refine ⟨(he p t).1,?_⟩
  intro v
  exact ((he p t).2 v).trans (congrArg (C p (N.differential p v) + ·) (hr p t))

end
end JointTopology.SphereNormal
