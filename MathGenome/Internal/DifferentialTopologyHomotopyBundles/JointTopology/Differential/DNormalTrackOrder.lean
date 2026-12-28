import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalTrackOrder
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.BoundaryCones
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign
noncomputable section
namespace JointTopology.NormalFrame
open SmoothManifolds SectionData BundleData BundleOperationsData Filter Topology Set QuotientBundles
open scoped ContDiff
universe u
set_option maxHeartbeats 900000
variable {m : ℕ}
private abbrev P (m : ℕ) := ℝ × Euclidean m

private lemma block (L : Module.End ℝ (P m)) (R : Module.End ℝ (Euclidean m))
    (h : ∀ p, (L p).2 = R p.2) : L.det = (L (1,0)).1 * R.det := by
  classical
  let b := Module.Basis.singleton Unit ℝ
  let d := Module.Free.chooseBasis ℝ (Euclidean m)
  let A := (LinearMap.fst ℝ ℝ (Euclidean m)).comp (L.comp (LinearMap.inl ℝ ℝ _))
  let C := (LinearMap.fst ℝ ℝ (Euclidean m)).comp (L.comp (LinearMap.inr ℝ ℝ _))
  have eq : LinearMap.toMatrix (b.prod d) (b.prod d) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix d b C)
        0 (LinearMap.toMatrix d d R) := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix,A,C,h]
  rw [← LinearMap.det_toMatrix (b.prod d),eq,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,LinearMap.det_ring]
  rfl


private lemma signProd (a b : ℝ) : Real.sign (a*b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha|ha|ha <;> rcases lt_trichotomy b 0 with hb|hb|hb <;>
    try simp [ha,hb]
  · rw [Real.sign_of_neg ha,Real.sign_of_neg hb,Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; norm_num
  · rw [Real.sign_of_neg ha,Real.sign_of_pos hb,Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; norm_num
  · rw [Real.sign_of_pos ha,Real.sign_of_neg hb,Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; norm_num
  · rw [Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_pos (mul_pos ha hb)]; norm_num

private lemma ordered {g : ℝ → ℝ} {t r : ℝ} (hg : HasDerivAt g r t) (hr : 0 < r) :
    ∀ᶠ s in 𝓝 t, (t < s ↔ g t < g s) ∧ (s < t ↔ g s < g t) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hr)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs
  rcases lt_trichotomy s t with h|h|h
  · specialize hs h.ne
    rw [slope_def_field] at hs
    have h' := sub_neg.mp ((div_pos_iff.mp hs).resolve_left
      (fun H => (sub_neg.mpr h).not_gt H.2)).1
    exact ⟨iff_of_false h.not_gt h'.not_gt,iff_of_true h h'⟩
  · simp [h]
  · specialize hs h.ne'
    rw [slope_def_field] at hs
    have h' := sub_pos.mp ((div_pos_iff.mp hs).resolve_right
      (fun H => (sub_pos.mpr h).not_gt H.2)).1
    exact ⟨iff_of_true h h',iff_of_false h.not_gt h'.not_gt⟩

/- In the inverse coordinates of A the lower block of the transition
   derivative is (0,R). The two sign equations force a positive first
   diagonal entry. Restrict the inverse to a line of constant second coordinate. -/
private lemma compareMaps (A D : P m → P m) (x : P m)
    (ha : ContDiffAt ℝ 1 A x) (hd : DifferentiableAt ℝ D x)
    (R : Module.End ℝ (Euclidean m))
    (h : ∀ p, (fderiv ℝ D x p).2 = R (fderiv ℝ A x p).2)
    (s : ℝ) (h1 : s * Real.sign (fderiv ℝ A x).toLinearMap.det = 1)
    (h2 : s * Real.sign R.det * Real.sign (fderiv ℝ D x).toLinearMap.det = 1) :
    ∀ᶠ y in 𝓝 x, (A y).2 = (A x).2 →
      ((A x).1 < (A y).1 ↔ (D x).1 < (D y).1) ∧
      ((A y).1 < (A x).1 ↔ (D y).1 < (D x).1) := by
  have hn : (fderiv ℝ A x).toLinearMap.det ≠ 0 := by
    intro he
    simp [he] at h1
  have hi : Function.Bijective (fderiv ℝ A x).toLinearMap :=
    by
      have hker := not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
      have hin := LinearMap.ker_eq_bot.mp hker
      exact ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl) |>.mp hin)⟩
  let e := (LinearEquiv.ofBijective _ hi).toContinuousLinearEquiv
  have he : HasStrictFDerivAt A (e : P m →L[ℝ] P m) x := ha.hasStrictFDerivAt (by simp)
  let L := (fderiv ℝ D x).comp e.symm.toContinuousLinearMap
  have hb : ∀ p, (L p).2 = R p.2 := by
    intro p
    refine (h (e.symm p)).trans ?_
    change R (e (e.symm p)).2 = _
    rw [e.apply_symm_apply]
  have eq : (fderiv ℝ D x).toLinearMap = L.toLinearMap.comp (fderiv ℝ A x).toLinearMap := by
    apply LinearMap.ext; intro p
    change _ = fderiv ℝ D x (e.symm (e p))
    rw [e.symm_apply_apply]; rfl
  rw [eq,LinearMap.det_comp,block _ _ hb,signProd,signProd] at h2
  have hp : 0 < (L (1,0)).1 := by
    rcases Real.sign_apply_eq R.det with hr|hr|hr <;> rw [hr] at h2
    · have hs : Real.sign (L (1,0)).1 = 1 := by
        linear_combination h2 - Real.sign (L (1,0)).1 * h1
      simpa [hs] using Real.sign_mul_pos_of_ne_zero (L (1,0)).1 (by intro H; simp [H] at hs)
    · simp at h2
    · have hs : Real.sign (L (1,0)).1 = 1 := by
        linear_combination h2 - Real.sign (L (1,0)).1 * h1
      simpa [hs] using Real.sign_mul_pos_of_ne_zero (L (1,0)).1 (by intro H; simp [H] at hs)
  let j := he.localInverse A e x
  have hj : j (A x) = x := he.localInverse_apply_image
  have hh : HasFDerivAt (D ∘ j) L (A x) :=
    HasFDerivAt.comp _ (show HasFDerivAt D (fderiv ℝ D x) (j (A x)) by rw [hj]; exact hd.hasFDerivAt)
      he.to_localInverse.hasFDerivAt
  let a := fun t : ℝ => (t,(A x).2)
  have da : HasDerivAt a (1,0) (A x).1 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have ho := ordered ((hh.fst).comp_hasDerivAt _ da) hp
  filter_upwards [he.eventually_left_inverse, (ha.continuousAt.fst.tendsto.eventually ho)] with y hy ho'
  intro hy'
  have ay : a (A y).1 = A y := Prod.ext rfl hy'.symm
  have ax : a (A x).1 = A x := rfl
  change j (A y) = y at hy
  simpa only [Function.comp_apply,ay,ax,hj,hy] using ho'

variable {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
  (B : NormalBundle S T f) (o : DetData.SmoothOrientation T)
  (H : ℝ → ∀ x, BundleDefs.NormalFiber B x) (z : ℝ × M)

private def point (c : TangentIndex S) (y : ℝ × M) : P m := (y.1,(c.val y.2).val)

/- Boundarylessness lets an equality of germs on the source determine
   an equality on an open Euclidean neighborhood, also at times 0 and 1. -/
private lemma chartMap (hs : IsBoundaryless S) (c : TangentIndex S) (hc : z.2 ∈ c.val.source) :
    map (point c) (𝓝 z) = 𝓝 (point c z) := by
  have hn : (c.val z.2).val ∈ interior (modelSet m a) := by
    by_contra h
    have hb : z.2 ∈ JointTopology.boundary S :=
      ⟨c.val,c.property,hc,(mem_modelFace_iff_not_mem_interior _).mpr h⟩
    rw [hs] at hb
    exact hb
  change map (Prod.map (@id ℝ) (Subtype.val ∘ c.val)) (𝓝 (z.1,z.2)) =
    𝓝 (z.1,(c.val z.2).val)
  rw [nhds_prod_eq,← prod_map_right,← map_map,c.val.map_nhds_eq hc,
    map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hn),nhds_prod_eq]

private lemma changeChart (c d : TangentIndex S) (hc : z.2 ∈ c.val.source)
    (hd : z.2 ∈ d.val.source) :
    ∃ K : P m → P m, (fun y => K (point c y)) =ᶠ[𝓝 z] point d ∧
      DifferentiableAt ℝ K (point c z) ∧
      (fderiv ℝ K (point c z)).toLinearMap.det =
        ((coord c z.2 hc).symm.trans (coord d z.2 hd)).toLinearMap.det := by
  have hid : IsSmoothMap S S id := manifoldContDiff_id _ _ S.smoothStructure.property.1
  obtain ⟨U,ho,hu,F,hF,he⟩ := (hid z.2).2 c.val c.property d.val d.property hc hd
  have hf := (hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have hj (v : TangentSpace S z.2) : coord d z.2 hd v =
      fderiv ℝ F (c.val z.2).val (coord c z.2 hc v) :=
    differential_jacobian S S id hid z.2 LinearMap.id (differential_id S z.2)
      c.val d.val c.property d.property hc hd _ _
      (coordinateDerivationEquiv_isChartCoordinates S z.2 c.val c.property hc)
      (coordinateDerivationEquiv_isChartCoordinates S z.2 d.val d.property hd)
      U F ho hu hF he v
  have hk : HasFDerivAt (Prod.map (@id ℝ) F) _ (point c z) :=
    HasFDerivAt.prodMap (point c z) (hasFDerivAt_id (𝕜 := ℝ) z.1) hf.hasFDerivAt
  refine ⟨_,?_,hk.differentiableAt,?_⟩
  · filter_upwards [(continuous_snd.tendsto z).eventually he] with y hy
    exact Prod.ext rfl hy
  · rw [hk.fderiv]
    refine (block _ ((coord c z.2 hc).symm.trans (coord d z.2 hd)).toLinearMap ?_).trans (one_mul _)
    intro p
    have hh := hj ((coord c z.2 hc).symm p.2)
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm

private lemma domOpen (i : M) : IsOpen (domain B i) := by
  let := (normal B).topology
  let D := (normal B).bundle
  change IsOpen (D.baseSet i)
  exact D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet

private lemma signNear (A : P m → P m) (x : P m) (s : ℝ) (ha : ContDiffAt ℝ 1 A x)
    (h : s * Real.sign (fderiv ℝ A x).toLinearMap.det = 1) :
    ∀ᶠ y in 𝓝 x, s * Real.sign (fderiv ℝ A y).toLinearMap.det = 1 := by
  have ht : ContinuousAt (fun y => (fderiv ℝ A y).toLinearMap.det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (ha.continuousAt_fderiv (by simp))
  rcases lt_trichotomy (fderiv ℝ A x).toLinearMap.det 0 with hn|hn|hn
  · filter_upwards [ht.eventually (gt_mem_nhds hn)] with y hy
    rwa [Real.sign_of_neg hy,← Real.sign_of_neg hn]
  · simp [hn] at h
  · filter_upwards [ht.eventually (lt_mem_nhds hn)] with y hy
    rw [Real.sign_of_pos hy]; rwa [Real.sign_of_pos hn] at h

private def rep (i : M) (y : ℝ × M) : Euclidean m :=
  let := (normal B).topology
  rankEquiv m (((normal B).bundle.trivialization i ⟨y.2,H y.1 y.2⟩).2)

private lemma repZero (i : M) (hi : z.2 ∈ domain B i) (hz : H z.1 z.2 = 0) :
    rep B H i z = 0 :=
  (congrArg (fiber B i z.2 hi) hz).trans (fiber B i z.2 hi).map_zero

/- Differentiate the frame transition applied to F. Its varying operator
   contributes zero because F vanishes at the base point. -/
private lemma fiberChange (hs : IsBoundaryless S) (hz : H z.1 z.2 = 0)
    (c : TangentIndex S) (hc : z.2 ∈ c.val.source)
    (i j : M) (hi : z.2 ∈ domain B i) (hj : z.2 ∈ domain B j)
    (F G : P m → Euclidean m) (hf : DifferentiableAt ℝ F (point c z))
    (ef : (fun y => F (point c y)) =ᶠ[𝓝 z] rep B H i)
    (eg : (fun y => G (point c y)) =ᶠ[𝓝 z] rep B H j) (p : P m) :
    fderiv ℝ G (point c z) p =
      ((fiber B i z.2 hi).symm.trans (fiber B j z.2 hj)) (fderiv ℝ F (point c z) p) := by
  let := (normal B).topology
  let D := (normal B).bundle
  let r := rankEquiv m
  let x := point c z
  obtain ⟨U,ho,hu,A,hA,ha⟩ :=
    (bundleTransitionOperator_smooth D i j z.2 hi hj).2 c.val c.property hc
  have da := ((hA.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  let W := fun q : P m => A q.2 (r.symm (F q))
  have hw : G =ᶠ[𝓝 x] r ∘ W := by
    rw [show 𝓝 x = _ from (chartMap z hs c hc).symm]
    apply eventually_map.mpr
    filter_upwards [ef,eg,(continuous_snd.tendsto z).eventually ha,
      (continuous_snd.tendsto z).eventually ((domOpen B i).eventually_mem hi),
      (continuous_snd.tendsto z).eventually ((domOpen B j).eventually_mem hj)]
      with y hy gy ay iy jy
    change G (point c y) = r (A (c.val y.2).val (r.symm (F (point c y))))
    rw [gy,hy,ay]
    change r (D.fiberCoordinates j y.2 jy (H y.1 y.2)) =
      r (bundleTransitionOperator D i j y.2 (r.symm (r (D.fiberCoordinates i y.2 iy (H y.1 y.2)))))
    rw [r.symm_apply_apply,bundleTransitionOperator_apply D i j y.2 iy jy,
      LinearEquiv.symm_apply_apply]
  have h0 : F x = 0 := ef.self_of_nhds.trans (repZero B H z i hi hz)
  have dw := (da.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).clm_apply
    (r.symm.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt)
  have df := r.toContinuousLinearMap.hasFDerivAt.comp x dw
  rw [hw.fderiv_eq]
  refine (congrArg (fun L : P m →L[ℝ] Euclidean m => L p) df.fderiv).trans ?_
  have ax : A x.2 = bundleTransitionOperator D i j z.2 := ha.self_of_nhds
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Function.comp_apply,h0,map_zero,
    add_zero,ax]
  rw [bundleTransitionOperator_apply D i j z.2 hi hj]
  rfl

private lemma selectSign (F : P m → Euclidean ((m+m)-m)) (x : P m)
    (hf : ContDiffAt ℝ ∞ F x) (l : P m →L[ℝ] ℝ)
    (hb : Function.Bijective (l.prod (fderiv ℝ F x))) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    s * Real.sign (fderiv ℝ (fun p => (l p, rankEquiv m (F p))) x).toLinearMap.det = 1 ∨
    s * Real.sign (fderiv ℝ (fun p => (-l p, rankEquiv m (F p))) x).toLinearMap.det = 1 := by
  let R := rankEquiv m
  let L := l.prod (R.toContinuousLinearMap.comp (fderiv ℝ F x))
  have hi : Function.Bijective L.toLinearMap :=
    ((Equiv.prodCongr (Equiv.refl ℝ) R.toEquiv).bijective.comp hb)
  have hn : L.toLinearMap.det ≠ 0 := (LinearEquiv.ofBijective _ hi).isUnit_det'.ne_zero
  let J : Module.End ℝ (P m) := (-LinearMap.id : Module.End ℝ ℝ).prodMap LinearMap.id
  have hj : J.det = -1 := by rw [LinearMap.det_prodMap,LinearMap.det_ring]; simp
  have hd := R.toContinuousLinearMap.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun p => (l p, rankEquiv m (F p))) L x := l.hasFDerivAt.prodMk hd
  have h₂ : HasFDerivAt (fun p => (-l p, rankEquiv m (F p))) (J.comp L.toLinearMap).toContinuousLinearMap x :=
    l.hasFDerivAt.neg.prodMk hd
  rw [h₁.fderiv,h₂.fderiv]
  change _ ∨ s * Real.sign (J.comp L.toLinearMap).det = 1
  rw [LinearMap.det_comp,hj,neg_one_mul,Real.sign_neg]
  rcases hs with hs|hs <;> rcases Real.sign_apply_eq_of_ne_zero _ hn with h|h <;> norm_num [hs,h]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

theorem trackOrder_conditional (laws : lawsType.{u}) : trackOrderType.{u} := by
  intro m a M N tM tN S T f hm hs hf B e he o H
  let := (normal B).topology
  intro _ z _ hz
  have law := laws hm hs hf B e he o
  refine ⟨?_,?_,?_⟩
  · intro c i hc hi F hF eq l hb
    have h := selectSign F (point c z) hF l hb _ (law c i z.2 hc hi).2.2.1
    have hg : ContDiffAt ℝ 1 (rankEquiv m ∘ F) (point c z) :=
      (rankEquiv m).contDiff.contDiffAt.comp _ (hF.of_le (by simp))
    have eg : (fun y => (rankEquiv m ∘ F) (point c y)) =ᶠ[𝓝 z] rep B H i :=
      eq.mono fun y hy => congrArg (rankEquiv m) hy
    rcases h with h|h
    · exact Or.inl ⟨hz,c,i,hc,hi,l,_,l.contDiff.contDiffAt,hg,EventuallyEq.rfl,eg,h⟩
    · exact Or.inr ⟨hz,c,i,hc,hi,fun p => -l p,_,l.contDiff.contDiffAt.neg,hg,EventuallyEq.rfl,eg,h⟩
  · rintro u ⟨_,c,i,hc,hi,U,F,hU,hF,eu,ef,h⟩
    have ht : Tendsto (point c) (𝓝 z) (𝓝 (point c z)) := (chartMap z hs.2 c hc).le
    have ht' := continuous_snd.tendsto z
    filter_upwards [ht.eventually (hU.eventually (by simp)),ht.eventually (hF.eventually (by simp)),
      eu.eventuallyEq_nhds,ef.eventuallyEq_nhds,
      ht'.eventually (c.val.open_source.eventually_mem hc),ht'.eventually ((domOpen B i).eventually_mem hi),
      ht'.eventually (law c i z.2 hc hi).2.2.2.1,
      ht.eventually (signNear _ _ _ (hU.prodMk hF) h)] with y uy fy ey gy cy iy sy dy
    intro _ hy
    exact ⟨hy,c,i,cy,iy,U,F,uy,fy,ey,gy,by rw [sy]; exact dy⟩
  · rintro u v ⟨_,c,i,hc,hi,U,F,hU,hF,eu,ef,hu⟩ ⟨_,d,j,hd,hj,V,G,hV,hG,ev,eg,hv⟩
    obtain ⟨K,ek,hk,dk⟩ := changeChart z c d hc hd
    have kx : K (point c z) = point d z := ek.self_of_nhds
    let A := fun p => (U p,F p)
    let C := fun p => (V p,G p)
    let D := C ∘ K
    let x := point c z
    let R := ((fiber B i z.2 hi).symm.trans (fiber B j z.2 hj)).toLinearMap
    have ha : ContDiffAt ℝ 1 A x := hU.prodMk hF
    have hc' : DifferentiableAt ℝ C (K (point c z)) := by
      rw [kx]; exact (hV.prodMk hG).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ D x := hc'.comp _ hk
    have eg' : (fun y => (G ∘ K) (point c y)) =ᶠ[𝓝 z] rep B H j := by
      filter_upwards [ek,eg] with y ky gy
      exact (congrArg G ky).trans gy
    have lower (p : P m) : (fderiv ℝ D x p).2 = R (fderiv ℝ A x p).2 := by
      have ff : fderiv ℝ F x = _ := (ha.differentiableAt (by simp)).hasFDerivAt.snd.fderiv
      have gg : fderiv ℝ (G ∘ K) x = _ := hD.hasFDerivAt.snd.fderiv
      have b := fiberChange B H z hs.2 hz c hc i j hi hj F (G ∘ K)
        (hF.differentiableAt (by simp)) ef eg' p
      rw [gg,ff] at b
      exact b
    have pos : frameSign B o c i z.2 * Real.sign R.det *
        Real.sign (fderiv ℝ D x).toLinearMap.det = 1 := by
      have eq : (fderiv ℝ D x).toLinearMap =
          (fderiv ℝ C (K (point c z))).toLinearMap.comp (fderiv ℝ K (point c z)).toLinearMap :=
        congrArg ContinuousLinearMap.toLinearMap (fderiv_comp _ hc' hk)
      rw [eq,kx,LinearMap.det_comp,dk,signProd]
      rw [(law c i z.2 hc hi).2.2.2.2.1 d j hd hj] at hv
      refine Eq.trans ?_ hv
      unfold R C point
      ac_rfl
    have cmp := compareMaps A D x ha hD R lower _ hu pos
    have ht : Tendsto (point c) (𝓝 z) (𝓝 x) := (chartMap z hs.2 c hc).le
    have ez : F x = 0 := ef.self_of_nhds.trans (repZero B H z i hi hz)
    have ux : (A x).1 = u z := eu.self_of_nhds
    have vx : (D x).1 = v z := (congrArg V kx).trans ev.self_of_nhds
    filter_upwards [ht.eventually cmp,eu,ev,ef,ek,
      (continuous_snd.tendsto z).eventually ((domOpen B i).eventually_mem hi)] with y cy uy vy fy ky iy
    intro _ hy
    have zy : F (point c y) = 0 := fy.trans (repZero B H y i iy hy)
    have dy : (D (point c y)).1 = v y := (congrArg V ky).trans vy
    have ay : (A (point c y)).1 = u y := uy
    specialize cy (zy.trans ez.symm)
    rwa [ux,vx,ay,dy] at cy

end JointTopology.NormalFrame

universe v8_closure_d3265a1e9b047a9f_u0
theorem _root_.«JointTopology».«NormalFrame».«trackOrder» : _root_.«JointTopology».«NormalFrame».«trackOrderType».{v8_closure_d3265a1e9b047a9f_u0} :=
  @_root_.«JointTopology».«NormalFrame».«trackOrder_conditional».{v8_closure_d3265a1e9b047a9f_u0} (@_root_.«JointTopology».«NormalFrame».«laws».{v8_closure_d3265a1e9b047a9f_u0})
