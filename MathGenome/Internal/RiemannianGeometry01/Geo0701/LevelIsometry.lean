import MathGenome.Internal.RiemannianGeometry01.Geo0701.GradientLevel
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProductExists
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FlowIsometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ParallelFlow
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LevelIsometry
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricFoundation
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Geo0701.LevelIsometry

open SmoothManifolds (scalarContDiffAt_iff scalarContDiffAt_of_chart manifoldContDiffAt_iff_oneChart
  differential differential_spec differential_jacobian differential_comp
  mem_globalSmoothAlgebra_iff mem_smoothGermAlgebra_iff productChart_source productChart_val)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.ProductData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.MaximalFlowData
  SmoothManifolds.PartitionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
  P202.CompletenessData P202.CompleteExponentialData P202.DistanceData P202.CurveData
open Specs.Geo0701.ParallelFlow
open Set Filter
open scoped Topology

universe u

open private product_chart_in_atlas from MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProductExists
open private scalar_comp_at from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {g : RiemannianMetric S} {C : Connection (tangentBundle S)} {b : GlobalSmooth S}
  {Φ : CurveFamily M}

private theorem smooth_return (hΦ : IsGlobalGradientFlow S g C b Φ) :
    IsSmoothMap S S (fun x => Φ.curve x (-b.val x)) := by
  intro p
  have hb := (scalarContDiffAt_iff _ _ _ _).mp ((mem_globalSmoothAlgebra_iff S b.val).mp b.property p)
  have hi : ContinuousAt (fun x => (-b.val x, x)) p :=
    hb.1.neg.prodMk continuousAt_id
  refine ⟨?_, ?_⟩
  · change ContinuousAt (flow Φ ∘ fun x => (-b.val x, x)) p
    exact ContinuousAt.comp (f := fun x : M => (-b.val x, x))
      (hΦ.smooth (-b.val p,p)).1 hi
  intro e he d hd hp hq
  obtain ⟨V, hV, hpV, B, hB, hBeq⟩ := hb.2 e he hp
  obtain ⟨U, hU, hpU, G, hG, hGeq⟩ := (hΦ.smooth (-b.val p,p)).2 e he d hd hp hq
  let A : Euclidean n → ℝ × Euclidean n := fun z => (-B z, z)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A V := hB.neg.prodMk contDiffOn_id
  have ha : A (e p).val = (-b.val p, (e p).val) :=
    Prod.ext (congrArg Neg.neg (hBeq.eq_of_nhds)) rfl
  obtain ⟨W, hWV, hW, hpW⟩ :=
    mem_nhds_iff.mp (inter_mem (hV.mem_nhds hpV)
      ((hA.continuousOn.continuousAt (hV.mem_nhds hpV)).preimage_mem_nhds
        (hU.mem_nhds (ha.symm ▸ hpU))))
  refine ⟨W, hW, hpW, G ∘ A, hG.comp (hA.mono (fun z hz => (hWV hz).1))
    (fun z hz => (hWV hz).2), ?_⟩
  filter_upwards [hBeq, hGeq.comp_tendsto hi] with x hx hGx
  simpa only [Function.comp_def, A, hx, flow] using hGx

private theorem smooth_inverse_pair {m : ℕ} {N : Type u} [TopologicalSpace N]
    (R : SmoothManifold m .euclidean N) (L : SmoothManifold 1 .euclidean ℝ)
    (K : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas K L.smoothStructure.val R.smoothStructure.val))
    (l : ModelChart 1 .euclidean ℝ) (hl : l ∈ L.smoothStructure.val)
    (hlU : l.source = univ) (hlc : ∀ t : ℝ, (l t).val 0 = t)
    (j : M → N) (hj : IsSmoothMap S R j) :
    IsSmoothMap S P (fun x => (b.val x, j x)) := by
  intro p
  have hb := (scalarContDiffAt_iff _ _ _ _).mp
    ((mem_globalSmoothAlgebra_iff S b.val).mp b.property p)
  obtain ⟨c,hc,hcp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨e,he,hep⟩ := R.smoothStructure.property.1.1 (j p)
  obtain ⟨U,hU,hpU,B,hB,hBeq⟩ := hb.2 c hc hcp
  obtain ⟨V,hV,hpV,J,hJ,hJeq⟩ := (hj p).2 c hc e he hcp hep
  let E := productChart K l e
  have hEP : E ∈ P.smoothStructure.val := product_chart_in_atlas L R K P hP l hl e he
  have hEp : (b.val p,j p) ∈ E.source := by simpa [E, productChart_source, hlU] using hep
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    P.smoothStructure.property.1 _ p).mpr
  refine ⟨hb.1.prodMk (hj p).1,c,hc,E,hEP,hcp,hEp,U ∩ V,hU.inter hV,⟨hpU,hpV⟩,
    fun z => K.linearEquiv (fun _ => B z, J z), ?_, ?_⟩
  · exact K.linearEquiv.contDiff.comp_contDiffOn
      ((contDiffOn_pi.mpr (fun _ => hB.mono inter_subset_left)).prodMk
        (hJ.mono inter_subset_right))
  · filter_upwards [hBeq,hJeq] with x hx hy
    rw [show (E (b.val x,j x)).val = K.linearEquiv ((l (b.val x)).val,(e (j x)).val)
      from productChart_val K l e _, hx, hy]
    congr 2
    funext a
    rw [Subsingleton.elim a 0, hlc]

private theorem scalar_chain_of_eq {m : ℕ} {N : Type u} [TopologicalSpace N]
    (R : SmoothManifold m .euclidean N) (f : M → N) (hf : IsSmoothMap S R f)
    (p : M) (r : N → ℝ) (s : M → ℝ)
    (hr : ScalarContDiffAt ⊤ R.smoothStructure.val r (f p))
    (he : r ∘ f = s) (v : TangentSpace S p) :
    scalarDerivative R r (f p) (differential S R f hf p v) = scalarDerivative S s p v := by
  have hs := he ▸ scalar_comp_at (hf p) hr
  apply differential_spec S R f hf p v (scalarGerm R r (f p)) (scalarGerm S s p) r
  · simp only [scalarGerm, dite_eq_left hr]
  · simp only [scalarGerm, dite_eq_left hs, he]

section Forward
variable {m : ℕ} {N : Type u} [TopologicalSpace N]
  (R : SmoothManifold m .euclidean N) (L : SmoothManifold 1 .euclidean ℝ)
  (K : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
  (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
  (hP : P.smoothStructure.val = maximalExtension ⊤
    (productAtlas K L.smoothStructure.val R.smoothStructure.val))
  (i : N → M) (hi : IsSmoothMap R S i)
  (hΦ : IsGlobalGradientFlow S g C b Φ)
  (l : ModelChart 1 .euclidean ℝ) (hl : l ∈ L.smoothStructure.val)
  (hlU : l.source = univ) (hlc : ∀ t : ℝ, (l t).val 0 = t)

include K hP hΦ l hl hlU hlc in
private theorem forward_local
    (hsnd : IsSmoothMap P R Prod.snd)
    (ht : ∀ t, IsSmoothMap S S (fun x => Φ.curve x t))
    (p : ℝ × N) :
    let f : ℝ × N → M := fun p => Φ.curve (i p.2) p.1
    ManifoldSmoothAt P.smoothStructure.val S.smoothStructure.val f p ∧
    ∀ (hf : IsSmoothMap P S f) (v : TangentSpace P p),
      differential P S f hf p v =
        scalarDerivative P Prod.fst p v • (gradient g b).val (f p) +
          differential S S _ (ht p.1) (i p.2)
            (differential R S i hi p.2 (differential P R Prod.snd hsnd p v)) := by
  dsimp only
  let j : ℝ × N → ℝ × M := fun q => (q.1, i q.2)
  have hj : ContinuousAt j p := continuous_fst.continuousAt.prodMk
    ((hi p.2).1.comp continuous_snd.continuousAt)
  obtain ⟨e, he, hep⟩ := R.smoothStructure.property.1.1 p.2
  obtain ⟨c, hc, hcp⟩ := S.smoothStructure.property.1.1 (i p.2)
  obtain ⟨d,hd,hdp⟩ := S.smoothStructure.property.1.1 (Φ.curve (i p.2) p.1)
  obtain ⟨V,hV,hpV,B,hB,hBeq⟩ := (hi p.2).2 e he c hc hep hcp
  obtain ⟨U,hU,hpU,G,hG,hGeq⟩ := (hΦ.smooth (j p)).2 c hc d hd hcp hdp
  let A : Euclidean (1+m) → ℝ × Euclidean n :=
    fun z => ((K.linearEquiv.symm z).1 0, B (K.linearEquiv.symm z).2)
  let W := (fun z => (K.linearEquiv.symm z).2) ⁻¹' V
  have hW : IsOpen W := hV.preimage K.linearEquiv.symm.continuous.snd
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A W :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp
      K.linearEquiv.symm.contDiff.fst).contDiffOn).prodMk
      (hB.comp K.linearEquiv.symm.contDiff.snd.contDiffOn (fun _ hz => hz))
  let E := productChart K l e
  have hEP : E ∈ P.smoothStructure.val :=
    product_chart_in_atlas L R K P hP l hl e he
  have hEp : p ∈ E.source := by
    simpa [E, productChart_source, hlU] using hep
  have hz : (E p).val ∈ W := by simpa [W, E, productChart_val] using hpV
  have ha : A (E p).val = (p.1, (c (i p.2)).val) := by
    simp [A, E, productChart_val, hlc, hBeq.eq_of_nhds]
  obtain ⟨O,hO,hOpen,hpO⟩ :=
    mem_nhds_iff.mp (inter_mem (hW.mem_nhds hz)
      ((hA.continuousOn.continuousAt (hW.mem_nhds hz)).preimage_mem_nhds
        (hU.mem_nhds (ha.symm ▸ hpU))))
  let f : ℝ × N → M := fun q => Φ.curve (i q.2) q.1
  have hGA : ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ A) O :=
    hG.comp (hA.mono (fun z hz => (hO hz).1)) (fun z hz => (hO hz).2)
  have heq : (fun q => (G ∘ A) (E q).val) =ᶠ[𝓝 p] fun q => (d (f q)).val := by
    filter_upwards [hBeq.comp_tendsto (continuous_snd.continuousAt (x := p)),
      hGeq.comp_tendsto hj] with q hq hg
    change B (e q.2).val = (c (i q.2)).val at hq
    change G (A (E q).val) = (d (f q)).val
    simpa [A, E, productChart_val, hlc, hq] using
      (show G (q.1, (c (i q.2)).val) = (d (f q)).val from hg)
  refine ⟨(manifoldContDiffAt_iff_oneChart _ _ _ P.smoothStructure.property.1
    S.smoothStructure.property.1 f p).mpr
      ⟨(hΦ.smooth (j p)).1.comp hj,E,hEP,d,hd,hEp,hdp,O,hOpen,hpO,G ∘ A,hGA,heq⟩, ?_⟩
  intro hf v
  let EP := (tangentStructure P).fiberCoordinates.equiv E hEP p hEp
  let EN := (tangentStructure R).fiberCoordinates.equiv e he p.2 hep
  let EC := (tangentStructure S).fiberCoordinates.equiv c hc (i p.2) hcp
  let ED := (tangentStructure S).fiberCoordinates.equiv d hd (f p) hdp
  let J := K.linearEquiv.symm.toContinuousLinearMap
  let J₁ := (ContinuousLinearMap.fst ℝ _ _).comp J
  let T := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp J₁
  let Z := (ContinuousLinearMap.snd ℝ _ _).comp J
  have hT : T (EP v) = scalarDerivative P Prod.fst p v := by
    have hcoord (q : ℝ × N) : T (E q).val = q.1 := by
      change (K.linearEquiv.symm (E q).val).1 0 = q.1
      simp [E, productChart_val, hlc]
    have hsm : ScalarContDiffAt ⊤ P.smoothStructure.val Prod.fst p :=
      scalarContDiffAt_of_chart P.smoothStructure.property.1 hEP hEp
        ⟨univ,isOpen_univ,mem_univ _,T,T.contDiff.contDiffOn,Eventually.of_forall hcoord⟩
    have hrep : Germ.ofFun (fun q => T (E q).val) = (scalarGerm P Prod.fst p).val := by
      simp only [scalarGerm, dite_eq_left hsm]
      exact Germ.coe_eq.mpr (Eventually.of_forall hcoord)
    change T (EP v) = v.val (scalarGerm P Prod.fst p)
    rw [SmoothManifolds.derivation_coordinate_formula P p E hEP hEp v
      (scalarGerm P Prod.fst p) T ⟨⟨univ,isOpen_univ,mem_univ _,T.contDiff.contDiffOn⟩,hrep⟩,
      T.fderiv]
    have hvec (z : Euclidean (1+m)) : z = ∑ a, z a • Pi.single a 1 := by
      classical
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a] <;> simp_all
    conv_lhs => rw [hvec (EP v)]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← SmoothManifolds.LieBrackets.coordinates_eval E hEP p hEp]
  have hZ : Z (EP v) = EN (differential P R Prod.snd hsnd p v) := by
    have hz' := differential_jacobian P R Prod.snd hsnd p _
      (differential_spec P R Prod.snd hsnd p) E e hEP he hEp hep EP EN
      ((tangentStructure P).fiberCoordinates.isCoordinates E hEP p hEp)
      ((tangentStructure R).fiberCoordinates.isCoordinates e he p.2 hep)
      univ Z isOpen_univ (mem_univ _) Z.contDiff.contDiffOn
      (Eventually.of_forall (fun q => by simp [Z,J,E,productChart_val])) v
    rw [Z.fderiv] at hz'
    exact hz'.symm
  have hBJ := differential_jacobian R S i hi p.2 _
    (differential_spec R S i hi p.2) e c he hc hep hcp EN EC
    ((tangentStructure R).fiberCoordinates.isCoordinates e he p.2 hep)
    ((tangentStructure S).fiberCoordinates.isCoordinates c hc (i p.2) hcp)
    V B hV hpV hB hBeq (differential P R Prod.snd hsnd p v)
  have hBd := (hB.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  have hGd := (hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hZA : Z (E p).val = (e p.2).val := by simp [Z,J,E,productChart_val]
  have hBz : HasFDerivAt B (fderiv ℝ B (e p.2).val) (Z (E p).val) := by
    rw [hZA]
    exact hBd.hasFDerivAt
  have hAd : HasFDerivAt A (T.prod ((fderiv ℝ B (e p.2).val).comp Z)) (E p).val :=
    T.hasFDerivAt.prodMk (hBz.comp _ Z.hasFDerivAt)
  have hGa : HasFDerivAt G (fderiv ℝ G (p.1,(c (i p.2)).val)) (A (E p).val) := by
    rw [ha]
    exact hGd.hasFDerivAt
  have hGAd := hGa.comp _ hAd
  apply ED.injective
  rw [differential_jacobian P S f hf p _ (differential_spec P S f hf p)
    E d hEP hd hEp hdp EP ED
    ((tangentStructure P).fiberCoordinates.isCoordinates E hEP p hEp)
    ((tangentStructure S).fiberCoordinates.isCoordinates d hd (f p) hdp)
    O (G ∘ A) hOpen hpO hGA heq v, hGAd.fderiv]
  change fderiv ℝ G (p.1, (c (i p.2)).val)
    (T (EP v), fderiv ℝ B (e p.2).val (Z (EP v))) = _
  rw [hT, hZ, ← hBJ]
  exact Geo0701.FlowIsometry.flow_differential S g C b Φ hΦ ht p.1 (i p.2)
    c hc d hd hcp hdp G hGd hGeq _ _

end Forward

private theorem inverse_metric {m : ℕ} {N : Type u} [TopologicalSpace N]
    (R : SmoothManifold m .euclidean N) (k : RiemannianMetric R)
    (E : N ≃ M) (hf : IsSmoothMap R S E) (hi : IsSmoothMap S R E.symm)
    (hm : IsMetricPreserving k g E (fun p => differential R S E hf p)) :
    IsMetricPreserving g k E.symm (fun p => differential S R E.symm hi p) := by
  intro p v w
  let f : M → M := E ∘ E.symm
  have he : f = id := funext E.apply_symm_apply
  let D := (differential R S E hf (E.symm p)).comp (differential S R E.symm hi p)
  have hD : IsDifferential S S f p D := differential_comp S R S E.symm E hi hf p _ _
    (differential_spec S R E.symm hi p) (differential_spec R S E hf (E.symm p))
  have hId : ∀ (f : M → M) (D : TangentSpace S p →ₗ[ℝ] TangentSpace S (f p)),
      f = id → IsDifferential S S f p D →
      pairing g (f p) (D v) (D w) = pairing g p v w := by
    intro q J hq hJ
    subst q
    have hj : J = LinearMap.id := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      apply LinearMap.ext
      intro a
      obtain ⟨r, _, hr⟩ := (mem_smoothGermAlgebra_iff S p _).mp a.property
      exact hJ z a a r hr.symm hr.symm
    rw [hj]
    rfl
  exact (hm (E.symm p) _ _).symm.trans (hId f D he hD)

private theorem isometry_length_inclusion {m : ℕ} {N : Type u} [TopologicalSpace N]
    (R : SmoothManifold m .euclidean N) (k : RiemannianMetric R)
    (E : N ≃ M) (hf : IsSmoothMap R S E) (hi : IsSmoothMap S R E.symm)
    (hm : IsMetricPreserving k g E (fun p => differential R S E hf p)) (p q : N) :
    pathLengths k p q ⊆ pathLengths g (E p) (E q) := by
  have hlocal : IsLocalIsometry k g E := by
    refine ⟨⟨hf, fun x => ⟨E.symm, hi (E x), E.symm_apply_apply x, ?_, ?_⟩⟩,
      _, differential_spec R S E hf, hm⟩
    · exact Eventually.of_forall E.symm_apply_apply
    · exact Eventually.of_forall E.apply_symm_apply
  rintro l ⟨a,z,γ,hp,hq,hl⟩
  obtain ⟨δ,hδ,hlen⟩ := P202.Geometry.MetricFoundation.localIsometry_length_exists k g E hlocal γ
  exact ⟨a,z,δ,(hδ a).trans (congrArg E hp),(hδ z).trans (congrArg E hq),hl.trans hlen.symm⟩

theorem level_isometry : Specs.Geo0701.LevelIsometry.level_isometryType.{u} := by
  intro n M _ _ S g C b hC hcomplete hn hzero hunit hparallel
  dsimp only
  obtain ⟨R,hι,k,_,hind,_⟩ := Geo0701.GradientLevel.zero_level g b hn hunit hzero
  obtain ⟨P,h,hprod⟩ := Geo0701.exists_real_product R k
  obtain ⟨Φ,hΦ⟩ := Geo0701.ParallelFlow.global_gradient_flow S g C hC hcomplete b hunit hparallel
  obtain ⟨ht,_,_,hφ⟩ := Geo0701.FlowIsometry.flow_isometry S g C b Φ hC hparallel hΦ
  have hproduct := hprod
  obtain ⟨L,gL,K,hL,hP,_,hsnd,_,hpair⟩ := hproduct
  obtain ⟨l,hl,hlU,_,hlc⟩ := hL.1
  let N := b.val ⁻¹' ({0} : Set ℝ)
  have himage (x : M) : Φ.curve x (-b.val x) ∈ N := by
    change b.val (Φ.curve x (-b.val x)) = 0
    rw [hΦ.translate_potential, add_neg_cancel]
  let j : M → N := fun x => ⟨Φ.curve x (-b.val x), himage x⟩
  have hj : IsSmoothMap S R j := SmoothManifolds.SubmanifoldRestrictions.restrict_embedded_target
    S S N _ R _ himage hι (smooth_return hΦ)
  let f : ℝ × N → M := fun p => Φ.curve p.2.val p.1
  have hbf (p : ℝ × N) : b.val (f p) = p.1 := by
    rw [show f p = Φ.curve p.2.val p.1 from rfl, hΦ.translate_potential,
      show b.val p.2.val = 0 from p.2.property, zero_add]
  let E : (ℝ × N) ≃ M :=
    { toFun := f
      invFun := fun x => (b.val x, j x)
      left_inv := by
        intro p
        apply Prod.ext (hbf p)
        apply Subtype.ext
        change Φ.curve (f p) (-b.val (f p)) = p.2.val
        rw [hbf, show f p = Φ.curve p.2.val p.1 from rfl, ← hΦ.add_time,
          add_neg_cancel, hΦ.initial]
      right_inv := by
        intro x
        change Φ.curve (Φ.curve x (-b.val x)) (b.val x) = x
        rw [← hΦ.add_time, neg_add_cancel, hΦ.initial] }
  have hi : IsSmoothMap S P E.symm :=
    smooth_inverse_pair (b := b) R L K P hP l hl hlU hlc j hj
  have hf : IsSmoothMap P S E := fun p =>
    (forward_local R L K P hP Subtype.val hι.1 hΦ l hl hlU hlc hsnd ht p).1
  have hm : IsMetricPreserving h g E (fun p => differential P S E hf p) := by
    intro p v w
    let X := (gradient g b).val (f p)
    let A := scalarDerivative P Prod.fst p
    let B := differential P R Prod.snd hsnd p
    let I := differential R S Subtype.val hι.1 p.2
    let D := differential S S _ (ht p.1) p.2.val
    have hdf (z : TangentSpace P p) : differential P S E hf p z =
        A z • X + D (I (B z)) :=
      (forward_local R L K P hP Subtype.val hι.1 hΦ l hl hlU hlc hsnd ht p).2 hf z
    have hXX : pairing g (f p) X X = 1 := by
      rw [← P202.Geometry.MetricFoundation.tangentNorm_sq, hunit, one_pow]
    have hX (z : TangentSpace P p) : pairing g (f p) X (D (I (B z))) = 0 := by
      have hchain := scalar_chain_of_eq S f hf p b.val Prod.fst ((mem_globalSmoothAlgebra_iff S b.val).mp b.property (f p))
        (funext hbf) z
      change scalarDerivative S b.val (f p) (differential P S E hf p z) = A z at hchain
      rw [hdf, map_add, map_smul, ← P202.Geometry.ScalarCalculus.gradient_characterization,
        ← P202.Geometry.ScalarCalculus.gradient_characterization] at hchain
      change A z * pairing g (f p) X X + pairing g (f p) X (D (I (B z))) = A z at hchain
      rw [hXX, mul_one, add_eq_left] at hchain
      exact hchain
    have hX' : pairing g (f p) (D (I (B v))) X = 0 :=
      (g.symmetric _ _ _).trans (hX v)
    have hD : pairing g (f p) (D (I (B v))) (D (I (B w))) = pairing k p.2 (B v) (B w) :=
      (hφ p.1 p.2.val _ _).trans (hind p.2 _ _).symm
    rw [hdf, hdf, hpair]
    change pairing g (f p) (A v • X + D (I (B v))) (A w • X + D (I (B w))) =
      A v * A w + pairing k p.2 (B v) (B w)
    simp only [pairing, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hXX hX hX' hD ⊢
    rw [hXX, hX, hX', hD]
    ring
  refine ⟨R,hι,k,P,h,Φ,E,by omega,hind,hprod,hΦ,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,
    hf,hi,hm,?_⟩
  intro p q
  change sInf (pathLengths g (E p) (E q)) = sInf (pathLengths h p q)
  apply congrArg sInf
  apply Subset.antisymm _ (isometry_length_inclusion P h E hf hi hm p q)
  simpa only [E.symm_apply_apply] using
    isometry_length_inclusion S g E.symm hi hf (inverse_metric P h E hf hi hm) (E p) (E q)

end Geo0701.LevelIsometry
