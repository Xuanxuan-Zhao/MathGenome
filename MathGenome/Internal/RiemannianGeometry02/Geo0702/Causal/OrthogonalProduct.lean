import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.GradientFlow
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SpacelikeLevels
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.OrthogonalProduct
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProductExists
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanLineGeometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapClassData
open SmoothManifolds (manifoldContDiff_comp manifoldContDiffAt_comp manifoldContDiff_id
  manifoldContDiffAt_iff_oneChart productChart_val productChart_source subset_maximalExtension
  productAtlas_isContDiffAtlas exists_product_smoothManifold scalarContDiffAt_iff
  mem_globalSmoothAlgebra_iff mem_smoothGermAlgebra_iff differential differential_spec
  differential_comp differential_jacobian differential_diffeomorph appendCoordinates_castAdd
  globalToGerm derivation_kills_constants ScalarSmooth)
open SmoothManifolds.MapData SmoothManifolds.ProductData SmoothManifolds.TangentData
open SmoothManifolds.DifferentialData SmoothManifolds.MaximalFlowData
open SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open Geo0701.PseudoMetricData.Specs (PseudoMetric gradient gradientSquare)
open Geo0701Specs.RealProduct (tangentProjections)
open P202.MetricData P202.ConnectionData
open P202.Geometry.SmoothMetrics
open Set Filter
open scoped Topology ContDiff

universe u v w

open private lineProductCoordinates product_chart_in_atlas smooth_product_projections
  product_tangent_bijective lineProduct_first_coordinate scalarDerivative_chartCoordinate
  scalarDerivative_smooth_along_lift
  from MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProductExists
open private scalar_comp_at differential_unique
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open private temporal_gradient_timelike from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SpacelikeLevels

private theorem smoothComp {a b c : ℕ} {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {R : SmoothManifold a .euclidean A} {S : SmoothManifold b .euclidean B}
    {T : SmoothManifold c .euclidean C} {f : A → B} {g : B → C}
    (hf : IsSmoothMap R S f) (hg : IsSmoothMap S T g) :
    IsSmoothMap R T (g ∘ f) :=
  manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ _ hf hg

private theorem smoothToLine {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (A : SmoothManifold 1 .euclidean ℝ)
    (e : ModelChart 1 .euclidean ℝ) (he : e ∈ A.smoothStructure.val)
    (hU : e.source = univ) (heval : ∀ t, (e t).val 0 = t)
    (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f) :
    IsSmoothMap S A f := by
  intro p
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 p
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    A.smoothStructure.property.1 _ p).mpr
  refine ⟨(scalarContDiffAt_iff _ _ _ _).mp (hf p) |>.1,
    d, hd, e, he, hdp, hU.symm ▸ mem_univ _, ?_⟩
  have he' (s : ℝ) : (e s).val = fun _ => s := by
    ext i
    rw [Subsingleton.elim i 0]
    exact heval s
  change LocalCoordinateExtension ⊤ (fun q => (d q).val)
    (fun q => (e (f q)).val) p
  simp only [he']
  exact (hf p).2 d hd hdp

private theorem smoothPair {n m l : ℕ} {A : Type u} {B : Type v} {Q : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (R : SmoothManifold n .euclidean A) (S : SmoothManifold m .euclidean B)
    (U : SmoothManifold l .euclidean Q)
    (C : ProductCoordinates n .euclidean m .euclidean .euclidean)
    (P : SmoothManifold (n + m) .euclidean (A × B))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas C R.smoothStructure.val S.smoothStructure.val))
    {f : Q → A} {g : Q → B} (hf : IsSmoothMap U R f) (hg : IsSmoothMap U S g) :
    IsSmoothMap U P (fun x => (f x, g x)) := by
  intro p
  obtain ⟨e, he, hep⟩ := U.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hdp⟩ := R.smoothStructure.property.1.1 (f p)
  obtain ⟨j, hj, hjp⟩ := S.smoothStructure.property.1.1 (g p)
  have hchart : productChart C d j ∈ P.smoothStructure.val := hP.symm ▸
    subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
      R.smoothStructure.property.1 S.smoothStructure.property.1) ⟨d, hd, j, hj, rfl⟩
  apply (manifoldContDiffAt_iff_oneChart _ _ _ U.smoothStructure.property.1
    P.smoothStructure.property.1 _ p).mpr
  refine ⟨(hf p).1.prodMk (hg p).1, e, he, productChart C d j, hchart, hep, ?_, ?_⟩
  · rw [productChart_source]
    exact ⟨hdp, hjp⟩
  obtain ⟨V, hV, hpV, F, hF, heF⟩ := (hf p).2 e he d hd hep hdp
  obtain ⟨W, hW, hpW, G, hG, heG⟩ := (hg p).2 e he j hj hep hjp
  refine ⟨V ∩ W, hV.inter hW, ⟨hpV, hpW⟩, fun z => C.linearEquiv (F z, G z),
    C.linearEquiv.contDiff.contDiffOn.comp
      ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right))
      (mapsTo_univ _ _), ?_⟩
  filter_upwards [heF, heG] with q hqF hqG
  simp only [productChart_val, hqF, hqG]

private theorem flowSmooth {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (A : SmoothManifold 1 .euclidean ℝ)
    (e : ModelChart 1 .euclidean ℝ) (he : e ∈ A.smoothStructure.val)
    (hU : e.source = univ) (heval : ∀ t, (e t).val 0 = t)
    (P : SmoothManifold (1 + n) .euclidean (ℝ × M))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas (lineProductCoordinates n) A.smoothStructure.val S.smoothStructure.val))
    (F : CurveFamily M) (hF : ∀ z, FlowSmoothAt S F z) :
    IsSmoothMap P S (flow F) := by
  intro z
  let C := lineProductCoordinates n
  obtain ⟨d, hd, hdz⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨b, hb, hbz⟩ := S.smoothStructure.property.1.1 (flow F z)
  have hsrc : z ∈ (productChart C e d).source := by
    rw [productChart_source, hU]
    exact ⟨mem_univ _, hdz⟩
  obtain ⟨U, hU', hzU, G, hG, heG⟩ := (hF z).2 d hd b hb hdz hbz
  let J : Euclidean (1 + n) → ℝ × Euclidean n :=
    fun q => ((C.linearEquiv.symm q).1 0, (C.linearEquiv.symm q).2)
  have hJ : ContDiff ℝ ∞ J :=
    (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp
       C.linearEquiv.symm.contDiff.fst).prodMk C.linearEquiv.symm.contDiff.snd)
  have hJeq (q : ℝ × M) : J (productChart C e d q).val = (q.1, (d q.2).val) := by
    simp [J, productChart_val, heval]
  apply (manifoldContDiffAt_iff_oneChart _ _ _ P.smoothStructure.property.1
    S.smoothStructure.property.1 _ z).mpr
  refine ⟨(hF z).1, productChart C e d, product_chart_in_atlas A S C P hP e he d hd,
    b, hb, hsrc, hbz, J ⁻¹' U, hU'.preimage hJ.continuous, ?_, G ∘ J,
    hG.comp hJ.contDiffOn (fun _ h => h), ?_⟩
  · change J (productChart C e d z).val ∈ U
    rwa [hJeq]
  · exact heG.mono fun q hq => by simpa only [Function.comp_apply, hJeq] using hq

private theorem levelFlowDiffeomorph
    {n m : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    (T : GlobalSmooth S) (R : SmoothManifold m .euclidean (T.val ⁻¹' {0}))
    (hι : IsSmoothEmbedding R S Subtype.val) (F : CurveFamily M)
    (hF : ∀ z, FlowSmoothAt S F z) (hInv : ∀ p t, F.curve (F.curve p t) (-t) = p)
    (hTime : ∀ p t, T.val (F.curve p t) = T.val p + t)
    (A : SmoothManifold 1 .euclidean ℝ) (e : ModelChart 1 .euclidean ℝ)
    (he : e ∈ A.smoothStructure.val) (heU : e.source = univ)
    (heval : ∀ t, (e t).val 0 = t)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × (T.val ⁻¹' {0})))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas (lineProductCoordinates m) A.smoothStructure.val R.smoothStructure.val)) :
    ∃ Φ : Diffeomorph P.smoothStructure.val S.smoothStructure.val,
      (∀ z, Φ.toEquiv z = F.curve z.2.val z.1) ∧
      (∀ p, (Φ.toEquiv.symm p).1 = T.val p ∧
        (Φ.toEquiv.symm p).2.val = F.curve p (-T.val p)) ∧
      ∀ z, T.val (Φ.toEquiv z) = z.1 := by
  obtain ⟨Q, _, hQ⟩ := exists_product_smoothManifold A S (lineProductCoordinates n)
  have hflow := flowSmooth S A e he heU heval Q hQ F hF
  obtain ⟨hfst, hsnd⟩ := smooth_product_projections A R _ P hP
  have hforward : IsSmoothMap P S (fun z => F.curve z.2.val z.1) :=
    smoothComp (smoothPair A S P _ Q hQ hfst (smoothComp hsnd hι.1)) hflow
  have hT := (mem_globalSmoothAlgebra_iff S T.val).mp T.property
  have hneg : ScalarSmooth S.smoothStructure.val (fun p => -T.val p) := by
    intro p
    apply (scalarContDiffAt_iff _ _ _ _).mpr
    have hTv : VectorSmoothAt S.smoothStructure.val T.val p :=
      (scalarContDiffAt_iff _ _ _ _).mp (hT p)
    exact hTv.postcomp contDiff_neg
  have hnegT := smoothToLine S A e he heU heval _ hneg
  have hId : IsSmoothMap S S id := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have hreturn : IsSmoothMap S S (fun p => F.curve p (-T.val p)) :=
    smoothComp (smoothPair A S S _ Q hQ hnegT hId) hflow
  have hlevel (p : M) : F.curve p (-T.val p) ∈ T.val ⁻¹' {0} := by
    change T.val (F.curve p (-T.val p)) = 0
    rw [hTime, add_neg_cancel]
  let back (p : M) : T.val ⁻¹' {0} := ⟨F.curve p (-T.val p), hlevel p⟩
  have hback : IsSmoothMap S R back :=
    SmoothManifolds.SubmanifoldRestrictions.restrict_embedded_target S S _ _ R _ hlevel hι hreturn
  have hinverse : IsSmoothMap S P (fun p => (T.val p, back p)) :=
    smoothPair A R S _ P hP (smoothToLine S A e he heU heval _ hT) hback
  have hclock (z : ℝ × (T.val ⁻¹' {0})) : T.val (F.curve z.2.val z.1) = z.1 := by
    have hz : T.val z.2.val = 0 := z.2.property
    rw [hTime, hz, zero_add]
  let B : (ℝ × (T.val ⁻¹' {0})) ≃ M :=
    { toFun := fun z => F.curve z.2.val z.1
      invFun := fun p => (T.val p, back p)
      left_inv := fun z => by
        apply Prod.ext
        · exact hclock z
        · apply Subtype.ext
          change F.curve (F.curve z.2.val z.1) (-T.val (F.curve z.2.val z.1)) = z.2.val
          rw [hclock]
          exact hInv z.2.val z.1
      right_inv := fun p => by
        change F.curve (F.curve p (-T.val p)) (T.val p) = p
        simpa only [neg_neg] using hInv p (-T.val p) }
  exact ⟨⟨B, hforward, hinverse⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, hclock⟩


private theorem scalarChain {n m : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (P : SmoothManifold m .euclidean N) (S : SmoothManifold n .euclidean M)
    (f : N → M) (hf : IsSmoothMap P S f) (b : GlobalSmooth S) (p : N)
    (v : TangentSpace P p) :
    scalarDerivative S b.val (f p) (differential P S f hf p v) =
      scalarDerivative P (b.val ∘ f) p v := by
  let c : GlobalSmooth P := ⟨b.val ∘ f, (mem_globalSmoothAlgebra_iff P _).mpr
    fun x => scalar_comp_at (hf x) ((mem_globalSmoothAlgebra_iff S _).mp b.property (f x))⟩
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative b.val b (f p) EventuallyEq.rfl,
    P202.Geometry.ConnectionForms.scalarDerivative_representative _ c p EventuallyEq.rfl]
  exact differential_spec P S f hf p v (globalToGerm S (f p) b) (globalToGerm P p c)
    b.val rfl rfl

private theorem differentialComp {n m l : ℕ} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    (R : SmoothManifold l .euclidean Q) (P : SmoothManifold m .euclidean N)
    (S : SmoothManifold n .euclidean M)
    (f : Q → N) (g : N → M) (hf : IsSmoothMap R P f) (hg : IsSmoothMap P S g) (p : Q) :
    differential R S (g ∘ f) (smoothComp hf hg) p =
      (differential P S g hg (f p)).comp (differential R P f hf p) := by
  apply differential_unique (@mem_smoothGermAlgebra_iff.{u}) R S _ (smoothComp hf hg) p
  · exact differential_spec R S _ (smoothComp hf hg) p
  · exact differential_comp R P S f g hf hg p _ _
      (differential_spec R P f hf p) (differential_spec P S g hg (f p))

private theorem timeDifferential {m n : ℕ} {N M : Type u}
    [TopologicalSpace N] [TopologicalSpace M]
    (R : SmoothManifold m .euclidean N) (S : SmoothManifold n .euclidean M)
    (A : SmoothManifold 1 .euclidean ℝ) (e : ModelChart 1 .euclidean ℝ)
    (he : e ∈ A.smoothStructure.val) (heU : e.source = univ)
    (heval : ∀ t, (e t).val 0 = t)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas (lineProductCoordinates m) A.smoothStructure.val R.smoothStructure.val))
    (hsnd : IsSmoothMap P R Prod.snd) (f : ℝ × N → M) (hf : IsSmoothMap P S f)
    (V : SmoothField (tangentStructure S)) (F : CurveFamily M)
    (hF : IsMaximalFamily V F) (hfull : ∀ p, (F.interval p).carrier = univ)
    (base : N → M) (heq : ∀ z, f z = F.curve (base z.2) z.1)
    (z : ℝ × N) (v : TangentSpace P z) (hv : tangentProjections R P hsnd z v = (1, 0)) :
    differential P S f hf z v = V.val (f z) := by
  let C := lineProductCoordinates m
  obtain ⟨d, hd, hdz⟩ := R.smoothStructure.property.1.1 z.2
  obtain ⟨b, hb, hbz⟩ := S.smoothStructure.property.1.1 (f z)
  let c := productChart C e d
  have hc := product_chart_in_atlas A R C P hP e he d hd
  have hcz : z ∈ c.source := by
    change z ∈ (productChart C e d).source
    rw [productChart_source, heU]
    exact ⟨mem_univ _, hdz⟩
  let EP := (tangentStructure P).fiberCoordinates.equiv c hc z hcz
  let ER := (tangentStructure R).fiberCoordinates.equiv d hd z.2 hdz
  let ES := (tangentStructure S).fiberCoordinates.equiv b hb (f z) hbz
  let B : Euclidean (1 + m) →L[ℝ] Euclidean m :=
    (ContinuousLinearMap.snd ℝ (Euclidean 1) (Euclidean m)).comp
      C.linearEquiv.symm.toContinuousLinearMap
  have hv₂ : differential P R Prod.snd hsnd z v = 0 := congrArg Prod.snd hv
  have hB := differential_jacobian P R Prod.snd hsnd z _
    (differential_spec P R Prod.snd hsnd z) c d hc hd hcz hdz EP ER
    ((tangentStructure P).fiberCoordinates.isCoordinates c hc z hcz)
    ((tangentStructure R).fiberCoordinates.isCoordinates d hd z.2 hdz)
    univ B isOpen_univ (mem_univ _) B.contDiff.contDiffOn
    (Eventually.of_forall (fun q => by simp [B, c])) v
  rw [B.fderiv, hv₂, map_zero] at hB
  have hv₁ : scalarDerivative P Prod.fst z v = 1 := congrArg Prod.fst hv
  rw [scalarDerivative_chartCoordinate P c hc z hcz _ Prod.fst
    (lineProduct_first_coordinate e heval d)] at hv₁
  have ht : (C.linearEquiv.symm (EP v)).1 0 = 1 := by
    have hh := appendCoordinates_castAdd 1 m (C.linearEquiv.symm (EP v)) 0
    change C.linearEquiv (C.linearEquiv.symm (EP v)) ((0 : Fin 1).castAdd m) = _ at hh
    simpa only [C.linearEquiv.apply_symm_apply, ← hh] using hv₁
  have hv_coord : EP v = C.linearEquiv ((fun _ => (1 : ℝ)), 0) := by
    apply C.linearEquiv.symm.injective
    rw [C.linearEquiv.symm_apply_apply]
    apply Prod.ext
    · funext i
      simpa only [Subsingleton.elim i 0] using ht
    · exact hB.symm
  obtain ⟨U, hU, hzU, G, hG, hrep⟩ := (hf z).2 c hc b hb hcz hbz
  have hJac := differential_jacobian P S f hf z _ (differential_spec P S f hf z)
    c b hc hb hcz hbz EP ES
    ((tangentStructure P).fiberCoordinates.isCoordinates c hc z hcz)
    ((tangentStructure S).fiberCoordinates.isCoordinates b hb (f z) hbz)
    U G hU hzU hG hrep v
  let path (t : ℝ) : Euclidean (1 + m) := C.linearEquiv ((fun _ => t), (d z.2).val)
  have hpath (t : ℝ) : path t = (c (t, z.2)).val := by
    rw [show (c (t, z.2)).val = C.linearEquiv ((e t).val, (d z.2).val) from
      productChart_val C e d (t, z.2)]
    have ht' : (e t).val = fun _ => t := by
      funext i
      simpa only [Subsingleton.elim i 0] using heval t
    simp only [path, ht']
  have hdp : HasDerivAt path (EP v) z.1 := by
    rw [hv_coord]
    have h₁ : HasDerivAt (fun t : ℝ => (fun _ : Fin 1 => t)) (fun _ => 1) z.1 :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_id z.1
    have h₂ := h₁.prodMk (hasDerivAt_const z.1 (d z.2).val)
    exact C.linearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z.1 h₂
  have hzpath : path z.1 = (c z).val := hpath _
  have hGd : HasFDerivAt G (fderiv ℝ G (c z).val) (c z).val :=
    ((hG.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  have hderr : HasDerivAt (G ∘ path) (fderiv ℝ G (c z).val (EP v)) z.1 := by
    have hGd' : HasFDerivAt G (fderiv ℝ G (c z).val) (path z.1) := by
      rw [hzpath]
      exact hGd
    exact hGd'.comp_hasDerivAt z.1 hdp
  have hnear : (G ∘ path) =ᶠ[𝓝 z.1] fun t => (b (f (t, z.2))).val := by
    have hcmap : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcmap.eventually hrep] with t ht'
    exact (congrArg G (hpath t)).trans ht'
  have hint := (hF (base z.2)).2.2.1.2 z.1 (hfull _ ▸ mem_univ _) b hb
    (show F.curve (base z.2) z.1 ∈ b.source from heq z ▸ hbz)
  have hd' : HasDerivAt (fun t => (b (f (t, z.2))).val) (ES (V.val (f z))) z.1 := by
    have hh := hint.2
    have hfun : (fun t => (b (F.curve (base z.2) t)).val) =
        fun t => (b (f (t, z.2))).val := funext fun t => congrArg (fun x => (b x).val)
          (heq (t, z.2)).symm
    rw [hfun] at hh
    have hmatch (p q : M) (hp : p ∈ b.source) (hq : q ∈ b.source) (h : p = q) :
        (tangentStructure S).fiberCoordinates.equiv b hb p hp (V.val p) =
          (tangentStructure S).fiberCoordinates.equiv b hb q hq (V.val q) := by
      subst q
      rfl
    rw [hmatch _ (f z) _ hbz (heq z).symm] at hh
    exact hh
  apply ES.injective
  exact hJac.trans ((hderr.congr_of_eventuallyEq hnear.symm).unique hd')


/-- Smoothness of a pulled back Gram coefficient needs bilinearity and smoothness
of the original form, and applies in particular to an indefinite metric. -/
private theorem pseudoPullback_smooth {n m : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {P : SmoothManifold m .euclidean N} {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : N → M) (hf : IsSmoothMap P S f)
    (i : TangentIndex P) (j k : Fin m) :
    SmoothOnBase P (fun q => g.form (f q)
      (differential P S f hf q (((tangentBundle P).trivialization i).symm q (Pi.single j 1)))
      (differential P S f hf q (((tangentBundle P).trivialization i).symm q (Pi.single k 1))))
      ((tangentBundle P).baseSet i) := by
  intro p hp
  let B := tangentBundle P
  let A := tangentBundle S
  let D := differential P S f hf
  let frame (j : Fin m) (q : N) := (B.trivialization i).symm q (Pi.single j 1)
  let v (j : Fin m) (q : N) : TangentSpace S (f q) := D q (frame j q)
  obtain ⟨c, hc⟩ := A.covers (f p)
  have hmap := differential_totalMap_smooth f hf D (differential_spec P S f hf)
  have hlift (j : Fin m) := manifoldContDiffAt_comp
    B.totalManifold.smoothStructure.property.1.1
    (localFrame_smoothAt i j p hp) (hmap ⟨p, frame j p⟩)
  let x (j : Fin m) (q : N) := ((A.trivialization c) ⟨f q, v j q⟩).2
  have hx (j : Fin m) : VectorSmoothAt P.smoothStructure.val (x j) p :=
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt A c ⟨f p, v j p⟩ hc).comp
      (g := fun q => (⟨f q, v j q⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S)))
      A.totalManifold.smoothStructure.property.1.1 (hlift j)
  let gram (a b : Fin n) (q : M) :=
    g.form q ((A.trivialization c).symm q (Pi.single a 1))
      ((A.trivialization c).symm q (Pi.single b 1))
  have hgram (a b : Fin n) : VectorSmoothAt P.smoothStructure.val (gram a b ∘ f) p :=
    (show VectorSmoothAt S.smoothStructure.val (gram a b) (f p) from g.smooth c a b _ hc).comp
      (g := f) S.smoothStructure.property.1.1 (hf p)
  have hsum : VectorSmoothAt P.smoothStructure.val
      (fun q => ∑ a : Fin n, ∑ b : Fin n, x j q a * (x k q b * gram a b (f q))) p := by
    apply VectorSmoothAt.sum
    intro a
    apply VectorSmoothAt.sum
    intro b
    have ha := (hx j).postcomp (ContinuousLinearMap.proj (R := ℝ) a).contDiff
    have hb := (hx k).postcomp (ContinuousLinearMap.proj (R := ℝ) b).contDiff
    exact (ha.prod ((hb.prod (hgram a b)).postcomp
      (contDiff_fst.mul contDiff_snd))).postcomp (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  have hopen : IsOpen (A.baseSet c) :=
    A.trivialization_baseSet c ▸ (A.trivialization c).open_baseSet
  filter_upwards [(hf p).1.preimage_mem_nhds (hopen.mem_nhds hc)] with q hq
  exact (bilinear_coordinates (A.fiberCoordinates c (f q) hq) (g.form (f q))
    (v j q) (v k q)).symm

/-- A slice inclusion has zero time component and identity spatial component. -/
private theorem sliceTangent {m : ℕ} {N : Type u} [TopologicalSpace N]
    (R : SmoothManifold m .euclidean N)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hsnd : IsSmoothMap P R Prod.snd)
    (htime : Prod.fst ∈ SmoothManifolds.globalSmoothAlgebra P)
    (s : ℝ) (hi : IsSmoothMap R P (fun x => (s, x))) (x : N)
    (v : TangentSpace R x) :
    tangentProjections R P hsnd (s, x) (differential R P (fun y => (s, y)) hi x v) = (0, v) := by
  apply Prod.ext
  · change scalarDerivative P Prod.fst (s, x)
      (differential R P (fun y => (s, y)) hi x v) = 0
    let b : GlobalSmooth P := ⟨Prod.fst, htime⟩
    rw [show Prod.fst = b.val from rfl, scalarChain R P _ hi b]
    let k : GlobalSmooth R := algebraMap ℝ (GlobalSmooth R) s
    change scalarDerivative R k.val x v = 0
    rw [P202.Geometry.ConnectionForms.scalarDerivative_representative k.val k x EventuallyEq.rfl]
    exact derivation_kills_constants (germEvaluation R x) v s
  · change differential P R Prod.snd hsnd (s, x)
      (differential R P (fun y => (s, y)) hi x v) = v
    have h := differentialComp R P R (fun y => (s, y)) Prod.snd hi hsnd x
    have hId : IsSmoothMap R R id := smoothComp hi hsnd
    have hd := differential_unique (@mem_smoothGermAlgebra_iff.{u}) R R id hId x
      (differential R R id hId x) LinearMap.id
      (differential_spec R R id hId x) (SmoothManifolds.differential_id R x)
    exact congrArg (fun K : TangentSpace R x →ₗ[ℝ] TangentSpace R x => K v) (h.symm.trans hd)


theorem orthogonal_product : Specs.Geo0702.Causal.OrthogonalProduct.OrthogonalProduct.{u} := by
  intro n M _ S X hX T hT hRange
  obtain ⟨_, _, R, hι, _⟩ := spacelike_cauchy_levels X hX T hT hRange 0
  obtain ⟨V, F, hV, hF, hfull, hsmooth, _, _, hinv, htime⟩ :=
    normalized_gradient_flow X hX T hT hRange
  obtain ⟨A, _, _, _, ⟨e, he, heU, _, heval⟩, _⟩ :=
    P202.Geometry.EuclideanLineGeometry.euclidean_line_geometry
  let C := lineProductCoordinates (n - 1)
  obtain ⟨P, _, hP⟩ := exists_product_smoothManifold A R C
  obtain ⟨Φ, hforward, hback, hclock⟩ :=
    levelFlowDiffeomorph S T R hι F hsmooth hinv htime A e he heU heval P hP
  obtain ⟨_, hsnd⟩ := smooth_product_projections A R C P hP
  let f := Φ.toEquiv
  have hf : IsSmoothMap P S f := Φ.contDiff_toFun
  let D := differential P S f hf
  let E := tangentProjections R P hsnd
  have hE z := product_tangent_bijective A R P hP e he heU heval hsnd z
  let J z := LinearEquiv.ofBijective (E z) (hE z)
  have hDinj z : Function.Injective (D z) := by
    obtain ⟨K, hK⟩ := differential_diffeomorph P S Φ z
    have h := differential_unique (@mem_smoothGermAlgebra_iff.{u}) P S f hf z (D z)
      K.toLinearMap (differential_spec P S f hf z) hK
    rw [h]
    exact K.injective
  let g := X.metric.toPseudoMetric
  have htimelike p := temporal_gradient_timelike X T hT p
  have hneg (p : M) : gradientSquare g T p < 0 := (htimelike p).2
  have hβS : ScalarSmooth S.smoothStructure.val (fun p => (-gradientSquare g T p)⁻¹) := by
    have hq := (mem_globalSmoothAlgebra_iff S _).mp
      (Geo0701.PseudoScalarCalculus.gradientSquare_smooth g T)
    apply SmoothManifolds.scalarContDiff_inv
    · intro p
      apply (scalarContDiffAt_iff _ _ _ _).mpr
      have hq' : VectorSmoothAt S.smoothStructure.val (gradientSquare g T) p :=
        (scalarContDiffAt_iff _ _ _ _).mp (hq p)
      exact hq'.postcomp contDiff_neg
    · exact fun p => (neg_pos.mpr (hneg p)).ne'
  let β : GlobalSmooth P := ⟨fun z => (-gradientSquare g T (f z))⁻¹,
    (mem_globalSmoothAlgebra_iff P _).mpr fun z => scalar_comp_at (hf z) (hβS (f z))⟩
  have hβpos z : 0 < β.val z := inv_pos.mpr (neg_pos.mpr (hneg (f z)))
  have htimeSmooth : Prod.fst ∈ SmoothManifolds.globalSmoothAlgebra P := by
    have hs : (T.val ∘ f) ∈ SmoothManifolds.globalSmoothAlgebra P :=
      (mem_globalSmoothAlgebra_iff P _).mpr fun z => scalar_comp_at (hf z)
        ((mem_globalSmoothAlgebra_iff S _).mp T.property (f z))
    rwa [show T.val ∘ f = Prod.fst from funext hclock] at hs
  have hDT (z) (v : TangentSpace P z) :
      Geo0701.PseudoMetricData.Specs.differential T (f z) (D z v) = (E z v).1 := by
    change scalarDerivative S T.val (f z) (D z v) = scalarDerivative P Prod.fst z v
    rw [scalarChain P S f hf T z, show T.val ∘ f = Prod.fst from funext hclock]
  have hTimeD (z) (v : TangentSpace P z) (hv : E z v = (1, 0)) : D z v = V.val (f z) :=
    timeDifferential R S A e he heU heval P hP hsnd f hf V F hF hfull Subtype.val hforward z v hv
  have horth (z) (v : TangentSpace P z) (hv : (E z v).1 = 0) :
      g.form (f z) (gradient g T (f z)) (D z v) = 0 := by
    rw [Geo0701.PseudoMetricData.gradient_pairing, hDT, hv]
  let slice (s : ℝ) (x : T.val ⁻¹' {0}) := (s, x)
  have hslice (s : ℝ) : IsSmoothMap R P (slice s) := by
    apply smoothPair A R R C P hP
    · apply smoothToLine R A e he heU heval
      exact SmoothManifolds.scalarContDiff_const _ _ _
    · exact manifoldContDiff_id ⊤ _ R.smoothStructure.property.1
  let I (s : ℝ) := differential R P (slice s) (hslice s)
  have hI (s : ℝ) (x : T.val ⁻¹' {0}) (v : TangentSpace R x) :
      E (s, x) (I s x v) = (0, v) := sliceTangent R P hsnd htimeSmooth s (hslice s) x v
  let fs (s : ℝ) := f ∘ slice s
  have hfs (s : ℝ) : IsSmoothMap R S (fs s) := smoothComp (hslice s) hf
  let Ds (s : ℝ) := differential R S (fs s) (hfs s)
  have hDs (s : ℝ) (x : T.val ⁻¹' {0}) (v : TangentSpace R x) :
      Ds s x v = D (s, x) (I s x v) :=
    congrArg (fun (K : TangentSpace R x →ₗ[ℝ] TangentSpace S (fs s x)) => K v)
      (differentialComp R P S (slice s) f (hslice s) hf x)
  let h (s : ℝ) : RiemannianMetric R :=
    { form := fun x => (g.form (fs s x)).compl₁₂ (Ds s x) (Ds s x)
      symmetric := fun x v w => g.symmetric (fs s x) (Ds s x v) (Ds s x w)
      positive := by
        intro x v hv
        change 0 < g.form (fs s x) (Ds s x v) (Ds s x v)
        rw [hDs]
        apply ConeAlgebra.timelikeOrthogonalPositive (f (s, x)) _ _ (htimelike (f (s, x)))
        · intro hz
          apply hv
          have hi0 : I s x v = 0 := hDinj (s, x) (hz.trans ((D (s, x)).map_zero).symm)
          simpa only [hI, map_zero, Prod.snd_zero] using congrArg
            (fun w => (E (s, x) w).2) hi0
        · exact horth (s, x) (I s x v) (congrArg Prod.fst (hI s x v))
      smooth := fun i j k => pseudoPullback_smooth g (fs s) (hfs s) i j k }
  have splitAt (z : ℝ × (T.val ⁻¹' {0})) (v w : TangentSpace P z) :
      g.form (f z) (D z v) (D z w) =
        -β.val z * (E z v).1 * (E z w).1 + pairing (h z.1) z.2 (E z v).2 (E z w).2 := by
    let t := (J z).symm (1, 0)
    have ht : E z t = (1, 0) := (J z).apply_symm_apply _
    have hdecomp (v : TangentSpace P z) :
        v = (E z v).1 • t + I z.1 z.2 (E z v).2 := by
      apply (hE z).injective
      rw [map_add, map_smul, ht, hI]
      generalize E z v = r
      rcases r with ⟨a, b⟩
      simp
    let q := gradientSquare g T (f z)
    let G := gradient g T (f z)
    have htD : D z t = q⁻¹ • G := by
      rw [hTimeD _ _ ht, congrFun hV (f z)]
      rfl
    have htt : g.form (f z) (D z t) (D z t) = -β.val z := by
      rw [htD, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      change q⁻¹ * (q⁻¹ * q) = -(-q)⁻¹
      rw [inv_mul_cancel₀ (hneg (f z)).ne, mul_one, inv_neg, neg_neg]
    have hmix (u : TangentSpace R z.2) :
        g.form (f z) (D z t) (D z (I z.1 z.2 u)) = 0 := by
      rw [htD, LinearMap.BilinForm.smul_left]
      change q⁻¹ * g.form (f z) G (D z (I z.1 z.2 u)) = 0
      rw [horth z _ (congrArg Prod.fst (hI z.1 z.2 u)), mul_zero]
    have hsp (a b : TangentSpace R z.2) :
        g.form (f z) (D z (I z.1 z.2 a)) (D z (I z.1 z.2 b)) = pairing (h z.1) z.2 a b := by
      change _ = g.form (f z) (Ds z.1 z.2 a) (Ds z.1 z.2 b)
      rw [hDs, hDs]
    conv_lhs =>
      rw [hdecomp v, hdecomp w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      htt, hmix, hsp, smul_eq_mul, mul_zero]
    rw [g.symmetric _ (D z (I z.1 z.2 (E z v).2)) (D z t), hmix]
    ring
  refine ⟨R, hι, A, e, he, heU, heval, C, P, hP, V, F, hV, hF, hfull,
    Φ, hforward, hback, hclock, hsnd, β, h, ?_, ?_⟩
  · intro i j k z hz
    let B := tangentBundle P
    let frame (j : Fin (1 + (n - 1))) (q : ℝ × (T.val ⁻¹' {0})) :=
      (B.trivialization i).symm q (Pi.single j 1)
    obtain ⟨d, hd, hdz⟩ := R.smoothStructure.property.1.1 z.2
    let c := productChart C e d
    have hc := product_chart_in_atlas A R C P hP e he d hd
    have hzc : z ∈ c.source := by
      change z ∈ (productChart C e d).source
      rw [productChart_source, heU]
      exact ⟨mem_univ _, hdz⟩
    have hreal (a : Fin (1 + (n - 1))) :=
      scalarDerivative_smooth_along_lift P c hc ((0 : Fin 1).castAdd (n - 1)) Prod.fst
        (lineProduct_first_coordinate e heval d) (frame a) z hzc (localFrame_smoothAt i a z hz)
    have hB : VectorSmoothAt P.smoothStructure.val β.val z :=
      (scalarContDiffAt_iff _ _ _ _).mp ((mem_globalSmoothAlgebra_iff P _).mp β.property z)
    have htimePart := ((hB.prod (hreal j)).postcomp
      (contDiff_fst.mul contDiff_snd) |>.prod (hreal k)).postcomp (contDiff_fst.mul contDiff_snd)
    have hfullPart := pseudoPullback_smooth g f hf i j k z hz
    have hsum := (show VectorSmoothAt P.smoothStructure.val _ z from hfullPart).prod htimePart
      |>.postcomp (contDiff_fst.add contDiff_snd)
    apply hsum.congr
    exact Eventually.of_forall fun q => by
      change g.form (f q) (D q (frame j q)) (D q (frame k q)) +
        β.val q * (E q (frame j q)).1 * (E q (frame k q)).1 =
        pairing (h q.1) q.2 (E q (frame j q)).2 (E q (frame k q)).2
      rw [splitAt q]
      ring
  · intro z
    refine ⟨hE z, rfl, hβpos z, hTimeD z, ?_, splitAt z⟩
    exact fun v hv => LinearMap.mem_ker.mpr ((hDT z v).trans hv)

end Geo0702.Causal
