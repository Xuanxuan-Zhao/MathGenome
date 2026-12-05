import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompositeVerticalOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.ProductsAndSigns
import Batteries.Tactic.OpenPrivate

/-! The quotient-first orientation of a smooth exact sequence and of the
composite vertical bundle in GEO-06 D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct Topology
open Set Filter Bundle

namespace Geo06.CompositeVerticalOrientation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.OrientationProductData _root_.SmoothManifolds.MetricSplittingData
open _root_.SmoothManifolds.OrientationProducts
open Specs.Geo06.CompositeVerticalOrientation
open Specs.Geo06.OrientedFiberIntegral (VerticalOrientation)
open Specs.Geo06.VerticalBundle

universe u

abbrev IsQuotientFirstDeterminant : IsQuotientFirstDeterminantType.{u} :=
  @IsQuotientFirstDeterminantValue

abbrev IsSmoothDeterminantRay : IsSmoothDeterminantRayType.{u} :=
  @IsSmoothDeterminantRayValue

open private append_eq_of_lift_difference modelLine eventually_eq_ray_of_positive
  continuousAt_modelLine_map from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

private def splitDeterminant
    {K L Q : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ K] [Module.Finite ℝ Q]
    {r s : ℕ} (hr : Module.finrank ℝ K = r) (hs : Module.finrank ℝ Q = s)
    (e : (Q × K) ≃ₗ[ℝ] L) :
    ((⋀[ℝ]^s Q) ⊗[ℝ] (⋀[ℝ]^r K)) ≃ₗ[ℝ] (⋀[ℝ]^(s + r) L) :=
  (LinearEquiv.ofBijective (determinantSumMap s r Q K)
    (determinantSumMap_bijective s r Q K hs hr)).trans (determinantMap (s + r) e)

private theorem ordered_determinant_of_split
    {K L Q : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ K] [Module.Finite ℝ Q]
    {r s : ℕ} (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q) (σ : Q →ₗ[ℝ] L)
    (hr : Module.finrank ℝ K = r) (hs : Module.finrank ℝ Q = s)
    (hi : Function.Injective i) (hker : LinearMap.range i = LinearMap.ker proj)
    (hσ : Function.RightInverse σ proj) (e : (Q × K) ≃ₗ[ℝ] L)
    (he : ∀ z, e z = σ z.1 + i z.2) :
    IsQuotientFirstDeterminant i proj (splitDeterminant hr hs e) := by
  let J : K →ₗ[ℝ] proj.ker := i.codRestrict proj.ker
    (fun v => hker ▸ LinearMap.mem_range_self i v)
  have hJsurj : Function.Surjective J := by
    intro z
    have hz : z.val ∈ i.range := by rw [hker]; exact z.property
    obtain ⟨v, hv⟩ := hz
    exact ⟨v, Subtype.ext hv⟩
  let eJ := LinearEquiv.ofBijective J
    ⟨fun v w h => hi (congrArg Subtype.val h), hJsurj⟩
  letI : Module.Finite ℝ proj.ker := Module.Finite.of_surjective J hJsurj
  have hrJ := eJ.finrank_eq.symm.trans hr
  intro v w lift hlift
  change exteriorPower.map (s + r) e.toLinearMap
      (orderedWedge s r Q K (exteriorPower.ιMulti ℝ s v) (exteriorPower.ιMulti ℝ r w)) = _
  rw [orderedWedge_basis, exteriorPower.map_apply_ιMulti]
  have hslots :
      e.toLinearMap ∘ Fin.append (fun j => (v j, 0)) (fun j => (0, w j)) =
        Fin.append (fun j => σ (v j)) (fun j => i (w j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
      simpa only [LinearEquiv.coe_coe, Prod.fst, Prod.snd, map_zero, add_zero] using he (v j, 0)
    · simp only [Function.comp_apply, Fin.append_right]
      simpa only [LinearEquiv.coe_coe, Prod.fst, Prod.snd, map_zero, zero_add] using he (0, w j)
  rw [hslots]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  rw [map_sub]
  apply sub_eq_zero.mpr
  exact append_eq_of_lift_difference proj.ker hrJ
    (φ.compAlternatingMap (exteriorPower.ιMulti ℝ (s + r)))
    (fun j => σ (v j)) lift (fun j => J (w j))
    (fun j => by rw [LinearMap.mem_ker, map_sub, hσ, hlift, sub_self])

private theorem locally_constant_chart_pullback
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set Y} (hs : IsOpen s) {f : X → Y} (hf : Continuous f)
    {g : s → Z} (hg : IsLocallyConstant g) (x : X) (hx : f x ∈ s) :
    ∀ᶠ z in 𝓝 x, ∃ hz : f z ∈ s, g ⟨f z, hz⟩ = g ⟨f x, hx⟩ := by
  let t := {w : s | g w = g ⟨f x, hx⟩}
  have ht : IsOpen (Subtype.val '' t) :=
    hs.isOpenMap_subtype_val _ (hg.isOpen_fiber _)
  have hm : f x ∈ Subtype.val '' t := ⟨⟨f x, hx⟩, rfl, rfl⟩
  filter_upwards [hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hm)] with z hz
  obtain ⟨w, hw, he⟩ := hz
  exact ⟨he ▸ w.property, (congrArg g (Subtype.ext he)).symm.trans hw⟩

private theorem bundle_baseSet_open
    {m r : ℕ} {a : ModelKind} {E ι : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {K : E → Type u}
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℝ (K x)]
    [TopologicalSpace (TotalSpace (Euclidean r) K)]
    (B : SmoothVectorBundle S r ι K) (i : ι) : IsOpen (B.baseSet i) :=
  B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet

private theorem split_ray_locally_constant
    {m r s : ℕ} {a : ModelKind} {E ι κ τ : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {Q K L : E → Type u}
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℝ (Q x)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℝ (K x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
    [TopologicalSpace (TotalSpace (Euclidean s) Q)]
    [TopologicalSpace (TotalSpace (Euclidean r) K)]
    [TopologicalSpace (TotalSpace (Euclidean (s + r)) L)]
    (Bq : SmoothVectorBundle S s ι Q) (Bk : SmoothVectorBundle S r κ K)
    (Bl : SmoothVectorBundle S (s + r) τ L)
    (D : DirectSumBundle Bq Bk)
    (F : letI := D.space.topology; SmoothBundleIso D.space.bundle Bl)
    (oq : ∀ x, Module.Ray ℝ (⋀[ℝ]^s (Q x)))
    (ok : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (K x)))
    (hq : ∀ i, IsLocallyConstant (fun x : Bq.baseSet i =>
      Module.Ray.map (determinantMap s (Bq.fiberCoordinates i x.val x.property)) (oq x.val)))
    (hk : ∀ i, IsLocallyConstant (fun x : Bk.baseSet i =>
      Module.Ray.map (determinantMap r (Bk.fiberCoordinates i x.val x.property)) (ok x.val)))
    (j : τ) :
    letI := D.space.topology
    IsLocallyConstant (fun x : Bl.baseSet j =>
      letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bq x.val
      letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bk x.val
      Module.Ray.map (determinantMap (s + r) (Bl.fiberCoordinates j x.val x.property))
        (Module.Ray.map (determinantMap (s + r) (F.equiv x.val))
          (orderedProductRay (SmoothManifolds.ConstantRankBundles.finrank_fiber Bq x.val)
            (SmoothManifolds.ConstantRankBundles.finrank_fiber Bk x.val) (oq x.val) (ok x.val)))) := by
  classical
  letI := D.space.topology
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨i, hi⟩ := Bq.covers x.val
  obtain ⟨k, hkx⟩ := Bk.covers x.val
  let ρq (z : Bq.baseSet i) :=
    Module.Ray.map (determinantMap s (Bq.fiberCoordinates i z.val z.property)) (oq z.val)
  let ρk (z : Bk.baseSet k) :=
    Module.Ray.map (determinantMap r (Bk.fiberCoordinates k z.val z.property)) (ok z.val)
  have eq := locally_constant_chart_pullback (bundle_baseSet_open Bq i)
    continuous_subtype_val (hq i) x hi
  have ek := locally_constant_chart_pullback (bundle_baseSet_open Bk k)
    continuous_subtype_val (hk k) x hkx
  have hxD : x.val ∈ D.space.bundle.baseSet (i, k) :=
    (D.baseSet (i, k)).symm ▸ ⟨hi, hkx⟩
  let A : SmoothBundleMorphism D.space.bundle Bl := ⟨fun y => (F.equiv y).toLinearMap, F.smooth⟩
  let M := SmoothManifolds.ConstantRankBundles.morphismMatrix D.space.bundle Bl A (i, k) j
  have hM := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt
    D.space.bundle Bl A (i, k) j x.val hxD x.property
  let J := SmoothManifolds.BundleOperations.sumCoordinates s r
  let R := orderedProductRay (by simp) (by simp) (ρq ⟨x.val, hi⟩) (ρk ⟨x.val, hkx⟩)
  let v := determinantMap (s + r) J R.someVector
  have hv : ContinuousAt (fun z : Bl.baseSet j =>
      modelLine (s + r) (exteriorPower.map (s + r) (M z.val).toLinearMap v)) x :=
    (continuousAt_modelLine_map hM v).comp continuous_subtype_val.continuousAt
  apply eventually_eq_ray_of_positive (modelLine (s + r)) _ _ hv
  filter_upwards [eq, ek] with z hzq hzk
  obtain ⟨hzq, eqz⟩ := hzq
  obtain ⟨hzk, ekz⟩ := hzk
  have hzD : z.val ∈ D.space.bundle.baseSet (i, k) :=
    (D.baseSet (i, k)).symm ▸ ⟨hzq, hzk⟩
  let H := Bl.fiberCoordinates j z.val z.property
  let P := D.space.bundle.fiberCoordinates (i, k) z.val hzD
  let L₀ := P.symm.trans ((F.equiv z.val).trans H)
  have hL : (M z.val).toLinearMap = L₀.toLinearMap := by
    apply LinearMap.ext
    intro t
    exact SmoothManifolds.ConstantRankBundles.morphismMatrix_apply
      D.space.bundle Bl A (i, k) j z.val hzD z.property t
  have hP := SmoothManifolds.MetricSplittings.sum_fiberCoordinates Bq Bk D i k z.val hzq hzk
  have hH : (F.equiv z.val).trans H =
      ((Bq.fiberCoordinates i z.val hzq).prodCongr (Bk.fiberCoordinates k z.val hzk)).trans
        (J.trans L₀) := by
    apply LinearEquiv.ext
    intro t
    change H (F.equiv z.val t) = L₀ (J (((Bq.fiberCoordinates i z.val hzq).prodCongr
      (Bk.fiberCoordinates k z.val hzk)) t))
    have hPt : P t = J (((Bq.fiberCoordinates i z.val hzq).prodCongr
        (Bk.fiberCoordinates k z.val hzk)) t) := LinearEquiv.congr_fun hP t
    rw [← hPt]
    simp [L₀]
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bq z.val
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bk z.val
  have hρ := orderedProductRay_transport
    (SmoothManifolds.ConstantRankBundles.finrank_fiber Bq z.val)
    (SmoothManifolds.ConstantRankBundles.finrank_fiber Bk z.val)
    (F.equiv z.val).symm H (Bq.fiberCoordinates i z.val hzq)
    (Bk.fiberCoordinates k z.val hzk) (J.trans L₀) hH (oq z.val) (ok z.val)
  change ρq ⟨z.val, hzq⟩ = _ at eqz
  change ρk ⟨z.val, hzk⟩ = _ at ekz
  change IsPositive _ (exteriorPower.map (s + r) (M z.val).toLinearMap v)
  rw [hL]
  rw [show (F.equiv z.val).symm.symm = F.equiv z.val by simp] at hρ
  rw [hρ]
  have hRay : orderedProductRay (by simp) (by simp)
      (ρq ⟨z.val, hzq⟩) (ρk ⟨z.val, hzk⟩) = R :=
    congrArg₂ (orderedProductRay (by simp) (by simp)) eqz ekz
  change IsPositive
    (Module.Ray.map (determinantMap (s + r) (J.trans L₀))
      (orderedProductRay _ _ (ρq ⟨z.val, hzq⟩) (ρk ⟨z.val, hzk⟩))) _
  rw [hRay]
  have hvec : exteriorPower.map (s + r) L₀.toLinearMap v =
      determinantMap (s + r) (J.trans L₀) R.someVector := by
    rw [determinantMap_trans]
    rfl
  rw [hvec]
  exact positive_map
    (show IsPositive R R.someVector from ⟨R.someVector_ne_zero, R.someVector_ray⟩)
    (determinantMap (s + r) (J.trans L₀))

private theorem orient_exact_sum_of_rank
    {m r s t : ℕ} {a : ModelKind} {E ι κ τ : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {Q K L : E → Type u}
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℝ (Q x)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℝ (K x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
    [TopologicalSpace (TotalSpace (Euclidean s) Q)]
    [TopologicalSpace (TotalSpace (Euclidean r) K)]
    [TopologicalSpace (TotalSpace (Euclidean t) L)]
    (Bq : SmoothVectorBundle S s ι Q) (Bk : SmoothVectorBundle S r κ K)
    (Bl : SmoothVectorBundle S t τ L)
    (i : SmoothBundleMorphism Bk Bl) (proj : SmoothBundleMorphism Bl Bq)
    (hi : ∀ x, Function.Injective (i.linearMap x))
    (hker : ∀ x, LinearMap.range (i.linearMap x) = LinearMap.ker (proj.linearMap x))
    (hsurj : ∀ x, Function.Surjective (proj.linearMap x))
    (h : s + r = t)
    (oq : ∀ x, Module.Ray ℝ (⋀[ℝ]^s (Q x)))
    (ok : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (K x)))
    (hq : IsSmoothDeterminantRay Bq oq) (hk : IsSmoothDeterminantRay Bk ok) :
    ∃ o : ∀ x, Module.Ray ℝ (⋀[ℝ]^t (L x)), IsSmoothDeterminantRay Bl o ∧
      ∀ x, ∃ D, IsQuotientFirstDeterminant (i.linearMap x) (proj.linearMap x) D ∧
        ∀ v w, IsPositive (oq x) v → IsPositive (ok x) w →
          IsPositive (o x) (cast (congrArg (fun n => ↥(⋀[ℝ]^n (L x))) h) (D (v ⊗ₜ[ℝ] w))) := by
  subst t
  obtain ⟨σ, hσ, _⟩ := SmoothManifolds.MetricSplittings.shortExact_splitting
    Bk Bl Bq i proj hi hsurj hker
  obtain ⟨D⟩ := Geo06.SmoothBundleOperations.exists_directSum Bq Bk
  letI := D.space.topology
  let F₀ (x : E) : (Q x × K x) ≃ₗ[ℝ] L x :=
    (LinearEquiv.prodComm ℝ (Q x) (K x)).trans
      (LinearEquiv.ofBijective ((i.linearMap x).coprod (σ.linearMap x))
        (SmoothManifolds.MetricSplittings.split_coprod_bijective _ _ _
          (hi x) (hker x) (hσ x)))
  have hF₀ (x : E) (z : Q x × K x) :
      F₀ x z = σ.linearMap x z.1 + i.linearMap x z.2 :=
    add_comm _ _
  have hF : IsSmoothMap D.space.bundle.totalManifold Bl.totalManifold
      (fun z => ⟨z.proj, F₀ z.proj z.snd⟩) := by
    simpa only [hF₀] using SmoothManifolds.MetricSplittings.coprod_smooth Bq Bl Bk σ i D
  let F : SmoothBundleIso D.space.bundle Bl :=
    ⟨F₀, hF, SmoothManifolds.MetricSplittings.inverse_smooth D.space.bundle Bl F₀ hF⟩
  let o (x : E) := by
    letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bq x
    letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bk x
    exact Module.Ray.map (determinantMap (s + r) (F.equiv x))
      (orderedProductRay (SmoothManifolds.ConstantRankBundles.finrank_fiber Bq x)
        (SmoothManifolds.ConstantRankBundles.finrank_fiber Bk x) (oq x) (ok x))
  refine ⟨o, split_ray_locally_constant Bq Bk Bl D F oq ok hq hk, ?_⟩
  intro x
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bq x
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber Bk x
  have hr := SmoothManifolds.ConstantRankBundles.finrank_fiber Bk x
  have hs := SmoothManifolds.ConstantRankBundles.finrank_fiber Bq x
  let J := splitDeterminant hr hs (F.equiv x)
  refine ⟨J, ordered_determinant_of_split _ _ (σ.linearMap x) hr hs
    (hi x) (hker x) (LinearMap.ext_iff.mp (hσ x)) (F.equiv x) (hF₀ x), ?_⟩
  intro v w hv hw
  exact positive_map (orderedProductRay_positive hs hr (oq x) (ok x) hv hw)
    (determinantMap (s + r) (F.equiv x))

/-- Transport the quotient and kernel rays through their exact sequence. -/
theorem orient_exact_sum : orient_exact_sumType.{u} := by
  intro m r s t a E ι κ τ _ S Q K L _ _ _ _ _ _ _ _ _ Vq Vk Vl i j hex oq ok hq hk
  by_cases hE : Nonempty E
  · obtain ⟨x⟩ := hE
    letI := SmoothManifolds.ConstantRankBundles.finite_fiber Vl x
    have h := (j.linearMap x).finrank_range_add_finrank_ker
    rw [← (hex x).2.1, LinearMap.finrank_range_of_inj (hex x).1,
      LinearMap.range_eq_top.mpr (hex x).2.2, finrank_top,
      SmoothManifolds.ConstantRankBundles.finrank_fiber Vq x,
      SmoothManifolds.ConstantRankBundles.finrank_fiber Vk x,
      SmoothManifolds.ConstantRankBundles.finrank_fiber Vl x] at h
    obtain ⟨o, ho, hD⟩ := orient_exact_sum_of_rank Vq Vk Vl i j
      (fun y => (hex y).1) (fun y => (hex y).2.1) (fun y => (hex y).2.2) h oq ok hq hk
    refine ⟨o, ho, fun y => ?_⟩
    obtain ⟨D, hD⟩ := hD y
    exact ⟨h, D, hD⟩
  · letI : IsEmpty E := not_nonempty_iff.mp hE
    refine ⟨fun x => isEmptyElim x, ?_, fun x => isEmptyElim x⟩
    intro l
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (isEmptyElim x.val : False).elim

private theorem bundleRay_pullback
    {m n r : ℕ} {a b : ModelKind} {E B ι : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {F : B → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean r) F)]
    (V : SmoothVectorBundle T r ι F) {p : E → B} (P : PullbackBundle V S p)
    (hp : Continuous p) (o : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (F x))) (ho : IsSmoothDeterminantRay V o) :
    letI := P.space.topology
    IsSmoothDeterminantRay P.space.bundle (fun x => o (p x)) := by
  letI := P.space.topology
  intro j
  let f (z : P.space.bundle.baseSet j) : V.baseSet j :=
    ⟨p z.val, by
      change z.val ∈ p ⁻¹' V.baseSet j
      rw [← P.baseSet j]
      exact z.property⟩
  have hf : Continuous f := (hp.comp continuous_subtype_val).subtype_mk _
  let g (z : P.space.bundle.baseSet j) :=
    Module.Ray.map (determinantMap r
      (P.space.bundle.fiberCoordinates j z.val z.property)) (o (p z.val))
  let gq (z : V.baseSet j) :=
    Module.Ray.map (determinantMap r
      (V.fiberCoordinates j z.val z.property)) (o z.val)
  have he : g = gq ∘ f := by
    funext z
    have heq : P.space.bundle.fiberCoordinates j z.val z.property =
        V.fiberCoordinates j (p z.val) (f z).property := by
      apply LinearEquiv.ext
      intro v
      exact P.coordinates j z.val (f z).property v
    exact congrArg (fun e => Module.Ray.map (determinantMap r e) (o (p z.val))) heq
  change IsLocallyConstant g
  rw [he]
  exact (ho j).comp_continuous hf

/-- Apply the exact-sum ray to the actual vertical kernel sequence. -/
theorem composite_orientation : composite_orientationType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp
  letI := Vp.space.topology
  letI := Vq.space.topology
  letI := Vqp.space.topology
  intro P
  letI := P.space.topology
  intro i j hex _ _ op oq
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hp x).1)
  have hqPull : IsSmoothDeterminantRay P.space.bundle (fun x => oq.val (p x)) :=
    bundleRay_pullback Vq.space.bundle P hp_cont oq.val oq.property
  have hpRay : IsSmoothDeterminantRay Vp.space.bundle op.val := op.property
  let Q := fun x : E => ↥(verticalSpace T U q hq (p x))
  let K := fun x : E => ↥(verticalSpace S T p hp x)
  let L := fun x : E => ↥(verticalSpace S U (q ∘ p) hqp x)
  -- Use the fixed instances and topologies of the three kernel bundles.
  have hexact := @orient_exact_sum m (m - n) (n - d) (m - d) a E B E E
    inferInstance S Q K L
    (fun x => verticalAddCommGroup T U q hq (p x))
    (fun x => verticalModule T U q hq (p x))
    (verticalAddCommGroup S T p hp) (verticalModule S T p hp)
    (verticalAddCommGroup S U (q ∘ p) hqp) (verticalModule S U (q ∘ p) hqp)
    P.space.topology Vp.space.topology Vqp.space.topology
    P.space.bundle Vp.space.bundle Vqp.space.bundle i j hex
    (fun x => oq.val (p x)) op.val hqPull hpRay
  obtain ⟨o, ho, hD⟩ := hexact
  let oriented : VerticalOrientation Vqp := ⟨o, ho⟩
  exact ⟨oriented, hD⟩

end Geo06.CompositeVerticalOrientation
