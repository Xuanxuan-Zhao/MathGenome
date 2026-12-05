import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberContractionCoefficients
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentFunctor
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace Geo06.FiberContractionCoefficients

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData SmoothManifolds.ProductData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.DifferentialData SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.LocalIntegrationData SmoothManifolds.CovectorData
open Specs.Geo06.FiberContractionCoefficients Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set Filter
open scoped Topology Classical

universe u

open private euclideanInteriorChart euclideanInteriorChart_source
  euclideanInteriorAtlas_isContDiffAtlas chart_interior_of_boundary_empty
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
open private productMapProperty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
open private evaluation_smooth_along evaluate_pullbackField from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

private theorem smooth_comp {d e g : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : SmoothManifold d a X} {Q : SmoothManifold e b Y} {R : SmoothManifold g c Z}
    {f : X → Y} {h : Y → Z} (hf : IsSmoothMap P Q f) (hh : IsSmoothMap Q R h) :
    IsSmoothMap P R (h ∘ f) :=
  fun x => SmoothManifolds.manifoldContDiffAt_comp Q.smoothStructure.property.1.1 (hf x) (hh (f x))

private theorem smooth_const {d e : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold d a X) (Q : SmoothManifold e b Y) (y : Y) :
    IsSmoothMap P Q (fun _ => y) := by
  intro x
  exact ⟨continuousAt_const, fun _ _ _ _ _ _ =>
    ⟨univ, isOpen_univ, trivial, fun _ => _, contDiffOn_const, EventuallyEq.rfl⟩⟩

/-- The Euclidean presentation of an open restriction retains every restricted
chart's ambient coordinates. -/
private theorem euclidean_restriction {n : ℕ} {b : ModelKind} {B : Type u}
    [TopologicalSpace B] (T : SmoothManifold n b B) (hT : intrinsicBoundary T = ∅)
    (U : Set B) (hU : IsOpen U) (R : SmoothManifold n b U)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas T.smoothStructure.val U hU))
    (c : ModelChart n b B) (hc : c ∈ T.smoothStructure.val) (t : U) :
    ∃ (R₀ : SmoothManifold n .euclidean U) (c₀ : ModelChart n .euclidean U),
      IsSmoothMap R₀ R id ∧ c₀ ∈ R₀.smoothStructure.val ∧
      (∀ s : U, s ∈ c₀.source ↔ s.val ∈ c.source) ∧
      ∀ s : U, (c₀ s).val = (c s.val).val := by
  have restricted_mem (d : ModelChart n b B) (hd : d ∈ T.smoothStructure.val) (s : U) :
      d.subtypeRestr (s := ⟨U, hU⟩) ⟨s⟩ ∈ R.smoothStructure.val := by
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1 U hU)
      ⟨⟨s⟩, d, hd, rfl⟩
  have hbd : intrinsicBoundary R = ∅ := by
    ext s
    obtain ⟨d, hd, hs⟩ := T.smoothStructure.property.1.1 s.val
    let d' := d.subtypeRestr (s := ⟨U, hU⟩) ⟨s⟩
    have hds : s ∈ d'.source := by simpa [d'] using hs
    exact (SmoothManifolds.intrinsicBoundary_iff_chart R d' (restricted_mem d hd s) s hds).trans
      ((SmoothManifolds.intrinsicBoundary_iff_chart T d hd s.val hs).symm.trans (by
        change s.val ∈ intrinsicBoundary T ↔ s ∈ (∅ : Set U)
        simp [hT]))
  let : T2Space U := R.topologicalManifold.hausdorff
  let : SecondCountableTopology U := R.topologicalManifold.secondCountable
  have hAt := euclideanInteriorAtlas_isContDiffAtlas R hbd
  let R₀ : SmoothManifold n .euclidean U :=
    ⟨⟨inferInstance, inferInstance, _, hAt.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hAt⟩⟩
  have source_iff (d : ModelChart n b U) (hd : d ∈ R.smoothStructure.val) (s : U) :
      s ∈ (euclideanInteriorChart d).source ↔ s ∈ d.source := by
    rw [euclideanInteriorChart_source]
    exact ⟨fun h => h.1, fun hs => ⟨hs, chart_interior_of_boundary_empty R hbd hd hs⟩⟩
  let c' := c.subtypeRestr (s := ⟨U, hU⟩) ⟨t⟩
  refine ⟨R₀, euclideanInteriorChart c', ?_,
    SmoothManifolds.subset_maximalExtension hAt ⟨c', restricted_mem c hc t, rfl⟩,
    fun s => (source_iff c' (restricted_mem c hc t) s).trans (by simp [c']), fun _ => rfl⟩
  intro s
  obtain ⟨d, hd, hs⟩ := R.smoothStructure.property.1.1 s
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    R₀.smoothStructure.property.1 R.smoothStructure.property.1 id s).mpr
  exact ⟨continuousAt_id, euclideanInteriorChart d,
    SmoothManifolds.subset_maximalExtension hAt ⟨d, hd, rfl⟩,
    d, hd, (source_iff d hd s).mpr hs, hs,
    ⟨univ, isOpen_univ, trivial, id, contDiff_id.contDiffOn, EventuallyEq.rfl⟩⟩

/-- A vector with constant chart coordinates is smooth over the chart source. -/
private theorem smooth_chart_vector {d : ℕ} {k : ModelKind} {X : Type u}
    [TopologicalSpace X] (Q : SmoothManifold d k X) (D : TangentBundleStructure Q)
    (e : ModelChart d k X) (he : e ∈ Q.smoothStructure.val) (v : Euclidean d)
    (x : X) (hx : x ∈ e.source) :
    letI := D.topology
    ManifoldSmoothAt Q.smoothStructure.val D.manifold.smoothStructure.val
      (fun q => (⟨q, if h : q ∈ e.source then (D.fiberCoordinates.equiv e he q h).symm v else 0⟩ :
        TotalSpace Q)) x := by
  classical
  letI := D.topology
  apply Geo06.TangentBundleStructure.lift_smoothAt_of_coeff Q D Q _ x e he hx (fun _ => v)
    ((SmoothManifolds.manifoldContDiff_id ⊤ _ Q.smoothStructure.property.1) x)
    (Geo06.SmoothBundleOperations.VectorSmoothAt.const _ v x)
  filter_upwards [e.open_source.mem_nhds hx] with q hq
  exact ⟨hq, by simp [hq]⟩

private theorem differential_linear_coordinates
    {d e : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold d a X) (Q : SmoothManifold e b Y)
    (f : X → Y) (hf : IsSmoothMap P Q f) (x : X)
    (c : ModelChart d a X) (hc : c ∈ P.smoothStructure.val) (hx : x ∈ c.source)
    (j : ModelChart e b Y) (hj : j ∈ Q.smoothStructure.val) (hy : f x ∈ j.source)
    (K : FiberCoordinates P) (L : FiberCoordinates Q)
    (M : Euclidean d →L[ℝ] Euclidean e) (v₀ : Euclidean e)
    (hM : ∀ q, M (c q).val + v₀ = (j (f q)).val) (v : Euclidean d) :
    differentialValue P Q f hf x ((K.equiv c hc x hx).symm v) =
      (L.equiv j hj (f x) hy).symm (M v) := by
  apply (L.equiv j hj (f x) hy).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := Geo06.TangentDifferential.differential_jacobian P Q f hf x
    (differentialValue P Q f hf x) (Geo06.TangentDifferential.differential_spec P Q f hf x)
    c j hc hj hx hy _ _ (K.isCoordinates c hc x hx) (L.isCoordinates j hj (f x) hy)
    univ (fun p => M p + v₀) isOpen_univ (mem_univ _) (M.contDiff.add contDiff_const).contDiffOn
    (Eventually.of_forall hM) ((K.equiv c hc x hx).symm v)
  rw [LinearEquiv.apply_symm_apply, (M.hasFDerivAt.add_const v₀).fderiv] at h
  exact h


private theorem derivative_of_equal_maps
    {d e : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold d a X) (Q : SmoothManifold e b Y)
    {f g : X → Y} (hf : IsSmoothMap P Q f) (hg : IsSmoothMap P Q g)
    (h : f = g) (x : X) (v : TangentSpace P x) :
    HEq (differentialValue P Q f hf x v) (differentialValue P Q g hg x v) := by
  subst g
  rfl

private theorem fiberDifferential_transport
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {x : E} {y : B} (x' : fiber p y) (h : x = x'.val)
    (v : TangentSpace S x) (w : TangentSpace T y)
    (hw : HEq (differentialValue S T p hp x v) w) :
    fiberDifferential (hp := hp) x' (h ▸ v) = w := by
  rcases x' with ⟨x', hx'⟩
  change x = x' at h
  subst x'
  change p x = y at hx'
  subst y
  exact eq_of_heq hw

private theorem evaluate_transport
    {m k : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E] {S : SmoothManifold m a E}
    (ω : Field S k) {x y : E} (h : x = y)
    (v : Fin k → TangentSpace S x) (w : Fin k → TangentSpace S y)
    (hw : ∀ i, HEq (v i) (w i)) :
    evaluate (TangentSpace S x) k (ω x) v = evaluate (TangentSpace S y) k (ω y) w := by
  subst y
  congr 1
  exact funext (fun i => eq_of_heq (hw i))

private theorem ambient_extension_on_chart
    {d : ℕ} {k : ModelKind} {X : Type u} [TopologicalSpace X] {Q : SmoothManifold d k X}
    {g : X → ℝ} {x : X} (hg : VectorSmoothAt Q.smoothStructure.val g x)
    (e : ModelChart d k X) (he : e ∈ Q.smoothStructure.val) (hx : x ∈ e.source)
    :
    ∃ W : Set (Euclidean d), IsOpen W ∧ (e x).val ∈ W ∧
      ∃ F : Euclidean d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
        ∀ q, q ∈ e.source → (e q).val ∈ W → F (e q).val = g q := by
  obtain ⟨V, hV, hxV, F, hF, hF_eq⟩ := hg.2 e he hx
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hF_eq
  have himage := e.isOpen_image_of_subset_source (e.open_source.inter hO) inter_subset_left
  obtain ⟨W, hW, hpre⟩ := isOpen_induced_iff.mp himage
  have hxW : (e x).val ∈ W := by
    change e x ∈ Subtype.val ⁻¹' W
    rw [hpre]
    exact ⟨x, ⟨hx, hxO⟩, rfl⟩
  refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, F, hF.mono inter_subset_left, ?_⟩
  intro q hq hqVW
  have hqW : e q ∈ Subtype.val ⁻¹' W := hqVW.2
  rw [hpre] at hqW
  obtain ⟨s, hs, hsq⟩ := hqW
  have hsq' := e.injOn hs.1 hq hsq
  exact hOsub (hsq' ▸ hs.2)

set_option maxHeartbeats 2000000 in
theorem transported_contraction_local_extension : transported_contraction_local_extensionType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V H y G U hU R hR k P f hP hf hbase
    G' e hfe A hA l ω hω C c hc I η hη d hd K t ht z hz
  let r := m - n
  obtain ⟨R₀, c₀, hR₀, hc₀, hsource, hcoord⟩ := euclidean_restriction T H.base_boundary U hU R hR c hc t
  obtain ⟨D, Q, _, hQ⟩ := SmoothManifolds.exists_ordinaryProduct_smoothManifold
    R₀ G.manifold (Or.inl rfl)
  have hprod := productMapProperty R₀ G.manifold D Q hQ
  have hQP : IsSmoothMap Q P id :=
    (hP.2.2 Q id).mpr ⟨smooth_comp (h := id) hprod.1 hR₀, hprod.2.1⟩
  have hfQ : IsSmoothMap Q S f := smooth_comp (f := id) hQP hf
  let j := productChart D c₀ d
  have hj : j ∈ Q.smoothStructure.val := by
    rw [hQ]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.productAtlas_isContDiffAtlas D ⊤ _ _
        R₀.smoothStructure.property.1 G.manifold.smoothStructure.property.1)
      ⟨c₀, hc₀, d, hd, rfl⟩
  have hjSource (q : U × fiber p y) : q ∈ j.source ↔ q.1.val ∈ c.source ∧ q.2 ∈ d.source := by
    rw [show j.source = c₀.source ×ˢ d.source from SmoothManifolds.productChart_source D c₀ d]
    exact and_congr_left' (hsource q.1)
  have hjCoord (q : U × fiber p y) :
      (j q).val = D.linearEquiv ((c q.1.val).val, (d q.2).val) := by
    rw [show (j q).val = D.linearEquiv ((c₀ q.1).val, (d q.2).val) from rfl, hcoord]
  have hxj := (hjSource (t, z)).mpr ⟨ht, hz⟩
  obtain ⟨TB⟩ := Geo06.TangentBundleStructure.exists_bundle Q
  let v (i : Fin l) : Euclidean n := Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1
  let w (i : Fin r) : Euclidean r := Pi.single i 1
  let directions : Fin (l + r) → Euclidean (n + r) :=
    Fin.append (fun i => D.linearEquiv (v i, 0)) (fun i => D.linearEquiv (0, w i))
  let vectors (q : U × fiber p y) (i : Fin (l + r)) :=
    if hq : q ∈ j.source then (TB.fiberCoordinates.equiv j hj q hq).symm (directions i) else 0
  let lifted (q : U × fiber p y) (i : Fin (l + r)) :=
    differentialValue Q S f hfQ q (vectors q i)
  have hlifted : letI := V.source.realization.space.topology
      ∀ i, ManifoldSmoothAt Q.smoothStructure.val
        V.source.realization.space.bundle.totalManifold.smoothStructure.val
        (fun q => ⟨f q, lifted q i⟩) (t, z) := by
    letI := TB.topology
    letI := V.source.tangent.topology
    letI := V.source.realization.space.topology
    intro i
    have h₁ := smooth_chart_vector Q TB j hj (directions i) (t, z) hxj
    have h₂ : IsSmoothMap TB.manifold V.source.tangent.manifold
        (fun q : TotalSpace Q => (⟨f q.1, differentialValue Q S f hfQ q.1 q.2⟩ : TotalSpace S)) :=
      Geo06.TangentFunctor.map_smooth Q S TB V.source.tangent f hfQ
    have h₃ := V.source.realization.smooth_from_original
    exact SmoothManifolds.manifoldContDiffAt_comp TB.manifold.smoothStructure.property.1.1
      h₁ (smooth_comp h₂ h₃ _)
  let value (q : U × fiber p y) :=
    evaluate (TangentSpace S (f q)) (l + r) (ω (f q)) (lifted q)
  have hvalue : VectorSmoothAt Q.smoothStructure.val value (t, z) :=
    evaluation_smooth_along Q f hfQ V.source ω hω (t, z) lifted hlifted
  obtain ⟨W, hW, hxW, F, hF, hFW⟩ :=
    ambient_extension_on_chart hvalue j hj hxj
  refine ⟨D.linearEquiv ⁻¹' W, F ∘ D.linearEquiv, hW.preimage D.linearEquiv.continuous,
    ?_, hF.comp D.linearEquiv.contDiff.contDiffOn (fun _ h => h), ?_⟩
  · change D.linearEquiv ((c t.val).val, (d z).val) ∈ W
    rw [← hjCoord (t, z)]
    exact hxW
  intro s hs u hu hsu
  have hq : (s, u) ∈ j.source := (hjSource (s, u)).mpr ⟨hs, hu⟩
  have hsu' : (j (s, u)).val ∈ W := by
    rw [hjCoord]
    exact hsu
  change F (D.linearEquiv ((c s.val).val, (d u).val)) = _
  rw [← hjCoord (s, u), hFW (s, u) hq hsu']
  let x := (e s).toEquiv u
  let L (i : Fin l) : TangentSpace S x.val :=
    hfe s u ▸ lifted (s, u) (Fin.castAdd r i)
  let frame (i : Fin r) := (K.equiv d hd u hu).symm (w i)
  have hL (i : Fin l) : fiberDifferential (hp := hp) x (L i) =
      (C.tangent.fiberCoordinates.equiv c hc s.val hs).symm (v i) := by
    apply fiberDifferential_transport x (hfe s u)
    have hpQ := smooth_comp hfQ hp
    let M := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean r)).comp
      D.linearEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hps : (p ∘ f) (s,u) ∈ c.source := by change p (f (s,u)) ∈ c.source; rw [hbase]; exact hs
    have hM (q : U × fiber p y) : M (j q).val + 0 = (c ((p ∘ f) q)).val := by
      change (D.linearEquiv.symm (j q).val).1 + 0 = (c (p (f q))).val
      rw [hjCoord, D.linearEquiv.symm_apply_apply, add_zero, hbase]
    have hdif := differential_linear_coordinates Q T (p ∘ f) hpQ (s,u)
      j hj hq c hc hps TB.fiberCoordinates C.tangent.fiberCoordinates M 0 hM
      (directions (Fin.castAdd r i))
    obtain ⟨_, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq Q S T f p hfQ hp (s,u)
    have hin : M (directions (Fin.castAdd r i)) = v i := by
      simp only [directions, Fin.append_left]
      exact congrArg Prod.fst (D.linearEquiv.symm_apply_apply (v i, 0))
    rw [hin, hcomp] at hdif
    change HEq (differentialValue S T p hp (f (s,u))
      (differentialValue Q S f hfQ (s,u) (vectors (s,u) (Fin.castAdd r i)))) _
    rw [show vectors (s,u) (Fin.castAdd r i) =
      (TB.fiberCoordinates.equiv j hj (s,u) hq).symm (directions (Fin.castAdd r i)) by simp [vectors, hq]]
    rw [LinearMap.comp_apply] at hdif
    rw [hdif]
    have hh : ∀ (b' : B) (hb' : b' = s.val) (hb : b' ∈ c.source),
        HEq ((C.tangent.fiberCoordinates.equiv c hc b' hb).symm (v i))
          ((C.tangent.fiberCoordinates.equiv c hc s.val hs).symm (v i)) := by
      intro b' hb' hb
      subst b'
      rfl
    exact hh _ (hbase (s,u)) hps
  have hvertical (i : Fin r) : HEq (lifted (s, u) (Fin.natAdd l i))
      (((G' s).tangent.equiv x (A s u (frame i))).val) := by
    let slice : fiber p y → U × fiber p y := fun q => (s, q)
    have hslice : IsSmoothMap G.manifold Q slice :=
      (hprod.2.2 G.manifold slice).mpr
        ⟨smooth_const G.manifold R₀ s,
          SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1⟩
    let M := D.linearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean r))
    have hM (q : fiber p y) : M (d q).val + D.linearEquiv ((c s.val).val, 0) = (j (slice q)).val := by
      change D.linearEquiv (0, (d q).val) + D.linearEquiv ((c s.val).val, 0) = (j (s,q)).val
      rw [← map_add, hjCoord]
      simp
    have hD := differential_linear_coordinates G.manifold Q slice hslice u d hd hu j hj hq
      K TB.fiberCoordinates M (D.linearEquiv ((c s.val).val, 0)) hM (w i)
    have hslicev : differentialValue G.manifold Q slice hslice u (frame i) =
        vectors (s,u) (Fin.natAdd l i) := by
      change _ = (TB.fiberCoordinates.equiv j hj (s,u) hq).symm
        (D.linearEquiv (0, w i)) at hD
      simpa only [frame, slice, vectors, dite_eq_left hq, directions, Fin.append_right] using hD
    obtain ⟨h₁, hchain₁⟩ := Geo06.TangentDifferential.differential_comp_eq
      G.manifold Q S slice f hslice hfQ u
    obtain ⟨h₂, hchain₂⟩ := Geo06.TangentDifferential.differential_comp_eq
      G.manifold (G' s).manifold S (e s).toEquiv Subtype.val
      (e s).contDiff_toFun (G' s).tangent.inclusion_smooth u
    have hAu : differentialValue G.manifold (G' s).manifold (e s).toEquiv
        (e s).contDiff_toFun u = (A s u).toLinearMap := by
      obtain ⟨D₀, hD₀, huniq⟩ := Geo06.TangentDifferential.differential_exists
        G.manifold (G' s).manifold (e s).toEquiv (e s).contDiff_toFun u
      exact (huniq _ (Geo06.TangentDifferential.differential_spec _ _ _ _ _)).trans
        (huniq _ (hA s u)).symm
    have hEq : f ∘ slice = Subtype.val ∘ (e s).toEquiv := funext (hfe s)
    have h := derivative_of_equal_maps G.manifold S h₁ h₂ hEq u (frame i)
    rw [hchain₁, hchain₂, LinearMap.comp_apply, LinearMap.comp_apply, hslicev, hAu] at h
    rw [(G' s).tangent.equiv_eq]
    exact h
  have hEval := evaluate_transport ω (hfe s u) (lifted (s,u))
    (Fin.append L (fun i => ((G' s).tangent.equiv x (A s u (frame i))).val)) (by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left, L]
        exact (eqRec_heq (hfe s u) _).symm
      · simpa only [Fin.append_right] using hvertical j)
  change value (s,u) = _
  rw [show value (s,u) = _ from hEval]
  rw [topCoefficient, evaluate_pullbackField]
  exact (hη s hs x L (fun i => A s u (frame i)) hL).symm

end Geo06.FiberContractionCoefficients
