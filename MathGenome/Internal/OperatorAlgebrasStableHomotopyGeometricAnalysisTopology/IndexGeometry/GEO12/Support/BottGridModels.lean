import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottGridModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottProductData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottGridCharacter

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridExcision
open CompactProduct LiftBundleGeometry LiftAveraging Equivariant.Relative
open ProductSumApproximation BottGridCharacter Set Psi.Summand
open scoped _root_.Manifold ContDiff Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000

variable {d : BundleData} {J : ProductAction d} {c : Corners d} (p : Grid c)
  (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total)

lemma grid_apply (x : d.M) (ξ : Cotangent d.M x) (u : d.D.total.fiber x)
    (v : c.fourth.total.fiber x) :
    p.path S T 0 x ξ (S.fiber x (u,v)) =
    T.fiber x (p.pp.h x ξ u + -(show d.H.total.fiber x from p.mm.w x ξ v), p.pp.w x ξ u + (show d.W.total.fiber x from p.mm.h x ξ v)) := by
  simp [Grid.path, Block.interpolate, Grid.patched, Block.graded, Corners.mm]
  exact ⟨rfl,rfl⟩

lemma lift_inter (G : ProductAction d) (L : Lift d) :
    SymbolIntertwines G.src G.hor L.h ∧ SymbolIntertwines G.src G.ver L.w := by
  obtain ⟨_,_,ha⟩ := L.limits.1
  obtain ⟨_,_,hb⟩ := L.limits.2
  exact (productApproximation LiftApproximation.averaging d G L.actions L.symbols ha hb).1

lemma grid_inter [MulAction J.group.G d.M] (U : FourthAction J c) (g : J.group.G) (x : d.M) (ξ : Cotangent d.M x)
    (hn : ξ ≠ 0) (v : S.bundle.fiber x) :
    p.path S T 0 _ (pushCov (z := J.z) g x ξ) (sumMap J.src U.z S g x v) =
      sumMap J.hor J.ver T g x (p.path S T 0 x ξ v) := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (S.fiber x).surjective v
  obtain ⟨ha,hb⟩ := lift_inter J p.pp
  obtain ⟨hd,hc⟩ := lift_inter U.mm p.mm
  rw [sumMap_apply,grid_apply,grid_apply,sumMap_apply,ha g x ξ hn,hb g x ξ hn]
  erw [hd g x ξ hn,hc g x ξ hn]
  erw [map_add,map_neg,map_add]
  rfl

lemma grid_iso (hr : p.Result) (x : d.M) (ξ : Cotangent d.M x) (hn : ξ ≠ 0) :
    Function.Bijective (p.path S T 0 x ξ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,S',T',_,_,hi,_⟩ := hr
  have h := hi 0 ⟨le_rfl,zero_le_one⟩ x ξ hn
  let A := (S.fiber x).symm.trans (S'.fiber x)
  let B := (T'.fiber x).symm.trans (T.fiber x)
  have eq : ⇑(p.path S T 0 x ξ) = B ∘ (p.path S' T' 0 x ξ) ∘ A := by
    funext v
    simp [A,B,Grid.path]
  rw [eq]
  exact B.bijective.comp (h.comp A.bijective)

lemma axis_scale {M : Manifold} {D E : SmoothBundle M ℂ} {P : Psi.Action D E}
    {σ : Psi.Symbol D E} (h : Psi.PrincipalSymbol 1 P σ)
    (x : M) (ξ : Cotangent M x) {t : ℝ} (ht : 0 < t) :
    zeroAxis σ x (t • ξ) = (t : ℂ) • zeroAxis σ x ξ := by
  by_cases hn : ξ = 0
  · simp [hn,zeroAxis]
  simp only [zeroAxis, ite_eq_right hn, ite_eq_right (smul_ne_zero ht.ne' hn),
    CalkinSymbol.homogeneous h x ξ hn ht,Real.rpow_one]

lemma lift_scale (G : ProductAction d) (L : Lift d) (m : d.M)
    (ξ : Cotangent d.M m) {t : ℝ} (ht : 0 < t) :
    L.h m (t • ξ) = (t : ℂ) • L.h m ξ ∧ L.w m (t • ξ) = (t : ℂ) • L.w m ξ := by
  obtain ⟨x,y,rfl⟩ := product_onto G m
  constructor
  · apply LinearMap.ext
    intro v
    apply (LiftAveraging.columns d.H G.i x (in_chart G x) y y).injective
    funext l
    have e : HorizontalCov d.Z G.i x y (t • ξ) = t • HorizontalCov d.Z G.i x y ξ := rfl
    rw [horizontal_value G L.symbols,e,axis_scale d.pa _ _ ht,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,Pi.smul_apply,horizontal_value G L.symbols]
  · apply LinearMap.ext
    intro v
    apply (rows d.W G.i x y x).injective
    funext l
    have e : VerticalCov d.Z (d.P.sec G.i x) y (t • ξ) =
        t • VerticalCov d.Z (d.P.sec G.i x) y ξ := rfl
    rw [vertical_value G L.symbols,e,axis_scale d.pb _ _ ht,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,Pi.smul_apply,vertical_value G L.symbols]

lemma grid_scale (U : FourthAction J c) (x : d.M) (ξ : Cotangent d.M x)
    {t : ℝ} (ht : 0 < t) :
    p.path S T 0 x (t • ξ) = (t : ℂ) • p.path S T 0 x ξ := by
  apply LinearMap.ext
  intro v
  obtain ⟨⟨u,w⟩,rfl⟩ := (S.fiber x).surjective v
  obtain ⟨ha,hb⟩ := lift_scale J p.pp x ξ ht
  obtain ⟨hd,hc⟩ := lift_scale U.mm p.mm x ξ ht
  erw [LinearMap.smul_apply,grid_apply,grid_apply,ha,hb,hc,hd,← map_smul]
  erw [Prod.smul_mk,smul_add,smul_neg,smul_add]
  rfl

section Sums
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D E B : SmoothBundle M ℂ}

private lemma branch (a : LinearAction z D)
    {f : ∀ x, B.fiber x →ₗ[ℂ] D.fiber x} {l : ∀ x, D.fiber x →ₗ[ℂ] B.fiber x}
    (hf : SmoothMap (D := B) (T := D) f) (hl : SmoothMap (D := D) (T := B) l)
    (u v : M) (w : Fin B.rank → ℂ) (i : Fin B.rank) (p : K.G × M)
    (hp : p.2 ∈ B.patch u ∧ z.act p.1 p.2 ∈ B.patch v) :
    ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun q : K.G × M => B.coord v _ (l _ (a.map q.1 q.2
        (f _ ((B.coord u q.2).symm w)))) i) p := by
  let x := p.2
  let y := z.act p.1 x
  let F := fun q : K.G × M => D.coord x q.2 (f _ ((B.coord u q.2).symm w))
  let A := fun (q : K.G × M) (j : Fin D.rank) =>
    D.coord y _ (a.map q.1 q.2 ((D.coord x q.2).symm (Pi.single j 1)))
  let L := fun (q : K.G × M) (k : Fin D.rank) =>
    B.coord v _ (l (z.act q.1 q.2) ((D.coord y _).symm (Pi.single k 1))) i
  have ho : IsOpen {q : K.G × M | q.2 ∈ D.patch x ∧ z.act q.1 q.2 ∈ D.patch y} :=
    ((D.opened x).preimage continuous_snd).inter ((D.opened y).preimage z.smooth.continuous)
  let : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ :=
    ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
      (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun q => ∑ j, F q j *
    ∑ k, A q j k * L q k) ?_ (Filter.Eventually.of_forall fun q => ?_)
  · apply contMDiffAt_finsetSum
    intro j _
    apply ContMDiffAt.mul
    · exact ((hf x u w j).contMDiffAt (((D.opened x).inter (B.opened u)).mem_nhds
        ⟨D.covers x,hp.1⟩)).comp p ((show ContMDiff (K.G.model.prod M.model) M.model ∞ (@Prod.snd K.G M) from contMDiff_snd) p)
    apply contMDiffAt_finsetSum
    intro k _
    exact ((a.smooth x y _ k).contMDiffAt (ho.mem_nhds ⟨D.covers x,D.covers y⟩)).mul
      (((hl v y _ i).contMDiffAt (((B.opened v).inter (D.opened y)).mem_nhds
        ⟨hp.2,D.covers y⟩)).comp p (z.smooth p))
  · have ex (b t : M) (r : D.fiber t) :
        r = ∑ j, D.coord b t r j • (D.coord b t).symm (Pi.single j 1) := by
      apply (D.coord b t).injective
      simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]
      exact pi_eq_sum_univ' _
    conv_lhs => dsimp only; rw [ex x q.2 (f _ _)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    conv_lhs => rw [ex y _ (a.map _ _ _)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl

variable (a : LinearAction z D) (b : LinearAction z E) {R : SumBundle D E}

def diagonal (h : SmoothSum R) : LinearAction z R.bundle := by
  letI := BottProductData.base z
  refine ⟨sumMap a b R,sumMap_one,sumMap_mul,?_⟩
  intro u v w i p hp
  have ha := branch a h.fst h.inl u v w i p hp
  have hb := branch b h.snd h.inr u v w i p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply (ha.add hb).congr_of_eventuallyEq
  filter_upwards with q
  simp only [sumMap,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.fst_apply,LinearMap.snd_apply,
    LinearMap.inl_apply,LinearMap.inr_apply]
  rw [Pi.add_apply,← Pi.add_apply,← map_add,← map_add,Prod.mk_add_mk,add_zero,zero_add]
def whole (B : SmoothBundle M ℂ) : Full B where
  e := (BottProductData.full B).op
  point := (BottProductData.full B).bundle.point
  idem := (BottProductData.full B).bundle.idem
  identity x := LinearMap.ext ((BottProductData.full B).symbol x)

def action (h : SmoothSum R) :
    letI := BottProductData.base z
    Equivariant.SummandAction (G := K.G) K.G.model (whole R.bundle).obj :=
  BottProductData.induced (diagonal a b h) (BottProductData.full R.bundle)

lemma action_law (h : SmoothSum R) :
    letI := BottProductData.base z
    Induced a b R (whole R.bundle) (action a b h) := by
  letI := BottProductData.base z
  intro g x v w hv
  rw [← sumMap_apply] at hv
  have e := eq_of_heq hv
  change ((BottProductData.full R.bundle).bundle.project x
    (reindex R.bundle (BottProductData.cancel z g x)
      (sumMap a b R g _ v.val))).val = _
  rw [BottProductData.project_val,reindex_apply,e]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ((sumMap_mul g g⁻¹ x (R.fiber x w)).symm.trans ?_)
  rw [mul_inv_cancel]
  exact sumMap_one x _

end Sums

section Boundary
variable {M : Manifold} {D E : SmoothBundle M ℂ}

def normalize (N : CotNorm M) (σ : Psi.Symbol D E) : Psi.Symbol D E :=
  fun x ξ => ((N.size x ξ : ℂ)⁻¹) • σ x ξ

lemma normalized_cont (N : CotNorm M) {σ : Psi.Symbol D E} (hσ : ContinuousSymbol σ) :
    ContinuousSeam (D := (whole D).obj) (T := (whole E).obj) univ
      (fun _ _ => restrictSym (whole D).obj (whole E).obj (normalize N σ)) := by
  intro a v
  let U := {q : ℝ × M × ℝ × (Fin M.dim → ℝ) | q.1 ∈ Icc (0:ℝ) 1 ∧
    q.2.1 ∈ operatorPatch D E a ∧ Edge univ q.2.1 q.2.2.1 (cov a q.2.1 q.2.2.2)}
  let f := fun q : ℝ × M × ℝ × (Fin M.dim → ℝ) => (q.2.1,q.2.2.2)
  have hf : Continuous f := continuous_snd.fst.prodMk continuous_snd.snd.snd
  have hn := (N.cont a).comp (hf.continuousOn (s := U))
    (fun _ h => ⟨h.2.1.1.1,trivial⟩)
  have hi := (Complex.continuous_ofReal.comp_continuousOn hn).inv₀
    (fun q h => Complex.ofReal_ne_zero.mpr (N.pos _ _ (univ_edge h.2.2).2).ne')
  apply continuousOn_pi.mpr
  intro j
  have hs := (hσ a j).comp
    ((continuous_snd.fst.prodMk (continuous_snd.snd.snd.prodMk
      (continuous_const (y := v)))).continuousOn (s := U)) (fun _ h => ⟨h.2.1,trivial⟩)
  refine (hi.mul hs).congr ?_
  intro q _
  change E.coord a _ ((whole E).obj.project _
    (normalize N σ _ _ (((whole D).obj.project _ _).val))).val j = _
  erw [full_project,full_project]
  change E.coord a q.2.1 (((N.size q.2.1 (cov a q.2.1 q.2.2.2) : ℂ)⁻¹) •
    σ q.2.1 (cov a q.2.1 q.2.2.2) ((D.coord a q.2.1).symm v)) j = _
  rw [map_smul]
  rfl

lemma normalized_iso (N : CotNorm M) (σ : Psi.Symbol D E) (x : M) (ξ : Cotangent M x)
    (hn : ξ ≠ 0) (hi : Function.Bijective (σ x ξ)) :
    Function.Bijective (restrictSym (whole D).obj (whole E).obj (normalize N σ) x ξ) := by
  have nz := inv_ne_zero (Complex.ofReal_ne_zero.mpr (N.pos _ _ hn).ne')
  exact (full_bijective (whole E) x).comp
    ((LinearEquiv.smulOfNeZero ℂ (E.fiber x) _ nz).bijective.comp
      (hi.comp (BottProductData.fiberEquiv (BottProductData.full D) x).symm.bijective))

lemma normalized_ray (N : CotNorm M) (σ : Psi.Symbol D E) (x : M) (ξ : Cotangent M x)
    {t : ℝ} (ht : 0 < t) (h : σ x (t • ξ) = (t : ℂ) • σ x ξ) :
    normalize N σ x (t • ξ) = normalize N σ x ξ := by
  have nz := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [normalize,h,N.scale,abs_of_pos ht,Complex.ofReal_mul,mul_inv_rev,
    mul_smul,inv_smul_smul₀ nz]

end Boundary

open Equivariant in
lemma invariant_restrict {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
    {D E F H : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {l : LinearAction z F} {r : LinearAction z H}
    {R : SumBundle D E} {B : SumBundle F H}
    (σ : Psi.Symbol R.bundle B.bundle) :
    letI := BottProductData.base z
    letI := BottProductData.regular z
    ∀ {u : SummandAction (G := K.G) K.G.model (whole R.bundle).obj}
      {v : SummandAction (G := K.G) K.G.model (whole B.bundle).obj},
    Induced a b R (whole R.bundle) u → Induced l r B (whole B.bundle) v →
    (∀ g x ξ, ξ ≠ 0 → ∀ w,
      σ _ (pushCov (z := z) g x ξ) (sumMap a b R g x w) = sumMap l r B g x (σ x ξ w)) →
    InvariantSymbol u v (restrictSym (whole R.bundle).obj (whole B.bundle).obj σ) := by
  letI := BottProductData.base z
  letI := BottProductData.regular z
  intro u v hu hv hi g x ξ hn
  apply LinearMap.ext
  intro w
  let τ := restrictSym (whole R.bundle).obj (whole B.bundle).obj σ
  have hs := eq_of_heq (inverse_val hu (fun _ _ => rfl) g x w)
  have ht := eq_of_heq (inverse_val hv (fun _ _ => rfl) g x (τ x ξ w))
  have he := eq_of_heq (push_eq (z := z) (backMap (M := M) K.G.model g) g⁻¹ rfl x ξ)
  change v.act g x (τ _ _ (inverseAct u g x w)) = τ x ξ w
  refine Eq.trans (congrArg (v.act g x) ?_) (Control.act_inverseAct v g x (τ x ξ w))
  apply Subtype.ext
  rw [ht]
  change ((whole B.bundle).obj.project _ (σ _ (Excision.push (backMap K.G.model g) x ξ)
    (inverseAct u g x w).val)).val = sumMap l r B g⁻¹ x
      ((whole B.bundle).obj.project x (σ x ξ w.val)).val
  erw [full_project,full_project,he,hs]
  exact hi g⁻¹ x ξ hn w.val

section Assemble
open Equivariant
variable (U : FourthAction J c) (hS : SmoothSum S) (hT : SmoothSum T)
  (N : CotNorm d.M)
  (hN : ∀ g x ξ, N.size _ (pushCov (z := J.z) g x ξ) = N.size x ξ)

include hN in
lemma invariant_grid :
    letI := BottProductData.base J.z
    letI := BottProductData.regular J.z
    InvariantSymbol (action J.src U.z hS) (action J.hor J.ver hT)
      (restrictSym (whole S.bundle).obj (whole T.bundle).obj (normalize N (p.path S T 0))) := by
  letI := BottProductData.base J.z
  letI := BottProductData.regular J.z
  apply invariant_restrict (normalize N (p.path S T 0)) (action_law J.src U.z hS)
    (action_law J.hor J.ver hT)
  intro g x ξ hn w
  unfold normalize
  rw [LinearMap.smul_apply,LinearMap.smul_apply,hN,grid_inter p S T U g x ξ hn,map_smul]

include hN in
def boundary (hr : p.Result) :
    letI := BottProductData.base J.z
    letI := BottProductData.regular J.z
    Seam (action J.src U.z hS) (action J.hor J.ver hT) := by
  letI := BottProductData.base J.z
  letI := BottProductData.regular J.z
  letI := (LiftBundleGeometry.Results.closed d.Z d.hX d.hF).1
  have hc := (approximation p S T hS hT).choose_spec.choose_spec.1
  refine ⟨univ,isCompact_univ,fun _ _ _ => trivial,
    fun _ => restrictSym (whole S.bundle).obj (whole T.bundle).obj (normalize N (p.path S T 0)),
    normalized_cont N hc,?_,?_,fun _ h => (h trivial).elim,?_⟩
  · intro x r ξ h
    exact normalized_iso N _ x ξ (univ_edge h).2 (grid_iso p S T hr x ξ (univ_edge h).2)
  · intro x r ξ _ t ht
    unfold restrictSym
    erw [normalized_ray N (p.path S T 0) x ξ ht (grid_scale p S T U x ξ ht)]
    rfl
  · intro g x r ξ h
    exact invariant_grid p S T U hS hT N hN g x ξ (univ_edge h).2

end Assemble

theorem gridSeam (U : FourthAction J c) (hr : p.Result) :
    Nonempty (GridSeam J p U.z) := by
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  obtain ⟨R,hR⟩ := existsSum hm d.D.total c.fourth.total
  obtain ⟨B,hB⟩ := existsSum hm d.H.total d.W.total
  obtain ⟨g,hg⟩ := ProductOrderReduction.invariantMetric hm J.z
  let N := ProductFredholm.cotLength g
  have hN := BottProductData.lengthInvariant hg
  letI := BottProductData.base J.z
  letI := BottProductData.regular J.z
  refine ⟨⟨R,B,hR,hB,hm,fun _ _ => rfl,
    whole R.bundle,whole B.bundle,action J.src U.z hR,action J.hor J.ver hB,
    action_law J.src U.z hR,action_law J.hor J.ver hB,
    boundary p R B U hR hB N hN hr,rfl,N,hN,?_⟩⟩
  intro x ξ _
  apply LinearMap.ext
  intro w
  change ((whole B.bundle).obj.project x (normalize N (p.path R B 0) x ξ
    ((whole R.bundle).obj.project x w).val)).val = _
  erw [full_project,full_project]
  rfl

section Inclusion
variable {X Y L : Manifold}

def globalChart (J : ProductAction d) :
    (d.X × d.F) ≃ₘ^∞⟮d.X.model.prod d.F.model,d.M.model⟯ d.M := by
  have hs : d.P.U J.i ×ˢ (univ : Set d.F) = univ := by rw [J.globalChart,univ_prod_univ]
  have ht : d.Z.region J.i = univ := by simp [Associated.region,J.globalChart]
  refine ⟨⟨d.Z.enter J.i,d.Z.leave J.i,?_,?_⟩,?_,?_⟩
  · obtain ⟨e,he,_,hf,hg⟩ := LiftBundleGeometry.Results.charts d.Z J.i
    rw [← hf,← hg]
    exact fun p => e.left_inv' (by rw [he,hs]; trivial)
  · exact fun x => LiftBundleGeometry.Results.enter_leave d.Z J.i x (by rw [ht]; trivial)
  · have h := LiftBundleGeometry.Results.enter_smooth d.Z J.i
    rw [hs] at h
    exact contMDiffOn_univ.mp h
  · have h := LiftBundleGeometry.Results.leave_smooth d.Z J.i
    rw [ht] at h
    exact contMDiffOn_univ.mp h

def productInclusion (J : ProductAction d)
    (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
    (a : D01_02.Inclusion X d.X) (b : D01_02.Inclusion Y d.F) :
    D01_02.Inclusion L d.M where
  f := globalChart J ∘ Prod.map a.f b.f ∘ e
  smooth := (globalChart J).contMDiff.comp ((a.smooth.prodMap b.smooth).comp e.contMDiff)
  embedding := (globalChart J).toHomeomorph.isOpenEmbedding.comp
    ((a.embedding.prodMap b.embedding).comp e.toHomeomorph.isOpenEmbedding)
  regular := by
    intro x
    have hd := (a.smooth.prodMap b.smooth).mdifferentiable (by simp)
    rw [mfderiv_comp x ((globalChart J).mdifferentiable (by simp) _)
      ((hd.comp (e.mdifferentiable (by simp))) x),
      mfderiv_comp x (hd _) (e.mdifferentiable (by simp) x),
      mfderiv_prodMap (a.smooth.mdifferentiable (by simp) _) (b.smooth.mdifferentiable (by simp) _)]
    exact ((globalChart J).mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
      (((a.regular _).prodMap (b.regular _)).comp
        (e.mfderivToContinuousLinearEquiv (by simp) x).bijective)

lemma product_equivariant (J : ProductAction d)
    (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
    (a : D01_02.Inclusion X d.X) (b : D01_02.Inclusion Y d.F)
    (u : BaseAction J.group X) (v : BaseAction J.group Y)
    (ha : ∀ g x, a.f (u.act g x) = J.x.act g (a.f x))
    (hb : ∀ g y, b.f (v.act g y) = J.y.act g (b.f y))
    (g : J.group.G) (x : L) :
    (productInclusion J e a b).f ((BottProductData.diagonal u v e.symm).act g x) =
      J.z.act g ((productInclusion J e a b).f x) := by
  change d.Z.enter J.i (Prod.map a.f b.f (e (e.symm (u.act g (e x).1,v.act g (e x).2)))) =
    J.z.act g (d.Z.enter J.i (a.f (e x).1,b.f (e x).2))
  rw [e.apply_symm_apply,Prod.map_apply,ha,hb,J.product]

variable {V₁ V₂ V : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma local_chart (f : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁)
    (g : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂) :
    ∃ U : Manifold, Nonempty (U ≃ₘ^∞⟮U.model,X.model.prod Y.model⟯ (X × Y)) := by
  letI := f.isLocalDiffeomorph.boundarylessManifold (by simp)
  letI := g.isLocalDiffeomorph.boundarylessManifold (by simp)
  have h : (X.model.prod Y.model).boundary (X × Y) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  let e : (Model X × Model Y) ≃L[ℝ] SmoothManifolds.ModelData.Euclidean (X.dim+Y.dim) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) _ _ (by
      rw [Module.finrank_prod]
      simp [Model,SmoothManifolds.ModelData.Euclidean])).toContinuousLinearEquiv
  exact ⟨_,⟨(BottProductData.Rechart.identify e h).symm⟩⟩

def sumChart (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
    (f : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁)
    (g : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂)
    (A : (V₁ × V₂) ≃ₗ[ℝ] V) : L ≃ₘ^∞⟮L.model,𝓘(ℝ,V)⟯ V :=
  let t : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,𝓘(ℝ,V₁ × V₂)⟯ (V₁ × V₂) :=
    { toEquiv := f.toEquiv.prodCongr g.toEquiv
      contMDiff_toFun := (f.contMDiff.comp contMDiff_fst).prodMk_space
        (g.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (f.symm.contMDiff.comp contDiff_fst.contMDiff).prodMk
        (g.symm.contMDiff.comp contDiff_snd.contMDiff) }
  (e.trans t).trans A.toContinuousLinearEquiv.toDiffeomorph

lemma sumChart_equivariant {K : CompactGroup} (u : BaseAction K X) (v : BaseAction K Y)
    (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
    (f : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁)
    (g : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂)
    (A : (V₁ × V₂) ≃ₗ[ℝ] V)
    {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
    {j : K.G →* (V ≃ₗᵢ[ℝ] V)}
    (hf : ∀ k x, f (u.act k x) = j₁ k (f x))
    (hg : ∀ k y, g (v.act k y) = j₂ k (g y))
    (ha : ∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y))) (k : K.G) (x : L) :
    sumChart e f g A ((BottProductData.diagonal u v e.symm).act k x) =
      j k (sumChart e f g A x) := by
  change A (Prod.map f g (e (e.symm (u.act k (e x).1,v.act k (e x).2)))) =
    j k (A (f (e x).1,g (e x).2))
  rw [e.apply_symm_apply,Prod.map_apply,hf,hg,ha]
end Inclusion

namespace Local
open Vertical D01_03 Equivariant Neighborhood
open private ket expandFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillator
open private generate from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottTrace
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : OrthonormalBasis (Fin r) ℝ V)
    {K : CompactGroup} (j : K.G →* (V ≃ₗᵢ[ℝ] V))

lemma unique_lift {g : V ≃ₗᵢ[ℝ] V} {P Q : Fiber r ≃ₗᵢ[ℂ] Fiber r}
    (hP : BottTrace.Exterior.Covers e g P) (hQ : BottTrace.Exterior.Covers e g Q) :
    P = Q := by
  have basis (s : Finset (Fin r)) : P (ket s) = Q (ket s) := by
    induction s using Finset.induction_on_min with
    | empty => exact hP.1.trans hQ.1.symm
    | insert i s hi ih => rw [← generate e hi,hP.2.1,hQ.2.1,ih]
  apply LinearIsometryEquiv.ext
  intro v
  rw [← expandFiber v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul,map_smul,basis]

def exterior : Action K.G (Fiber r) where
  toFun k := (BottTrace.Exterior.lift e (j k)).choose
  map_one' := by
    apply unique_lift e (BottTrace.Exterior.lift e (j 1)).choose_spec
    rw [map_one]
    exact ⟨rfl,fun _ _ _ => rfl,fun _ => rfl⟩
  map_mul' g h := by
    apply unique_lift e (BottTrace.Exterior.lift e (j (g*h))).choose_spec
    rw [_root_.map_mul]
    have hg := (BottTrace.Exterior.lift e (j g)).choose_spec
    have hh := (BottTrace.Exterior.lift e (j h)).choose_spec
    refine ⟨?_,?_,?_⟩
    · exact (congrArg _ hh.1).trans hg.1
    · intro x y w
      exact (congrArg _ (hh.2.1 x y w)).trans (hg.2.1 _ _ _)
    · intro w
      exact (hg.2.2 _).trans (congrArg _ (hh.2.2 w))

lemma exterior_covers (g : K.G) :
    BottTrace.Exterior.Covers e (j g) (exterior e j g) :=
  (BottTrace.Exterior.lift e (j g)).choose_spec

lemma smooth_bott : ContDiff ℝ ∞ (fun p : V × V => bott e p.1 p.2) := by
  unfold bott
  fun_prop

lemma smooth_lift (hj : SmoothOrth (K := K) j) (w : Fiber r) :
    ContMDiff K.G.model 𝓘(ℝ,Fiber r) ∞ (fun g => exterior e j g w) := by
  have basis (s : Finset (Fin r)) : ContMDiff K.G.model 𝓘(ℝ,Fiber r) ∞
      (fun g => exterior e j g (ket s)) := by
    induction s using Finset.induction_on_min with
    | empty =>
      exact contMDiff_const.congr fun g => (exterior_covers e j g).1
    | insert i s hi ih =>
      have hp : ContMDiff K.G.model 𝓘(ℝ,V × V) ∞
          (fun g => (j g (e i),j g 0)) :=
        (hj.comp (contMDiff_id.prodMk contMDiff_const)).prodMk_space
          (hj.comp (contMDiff_id.prodMk contMDiff_const))
      have ha := (smooth_bott e).contMDiff.comp hp
      refine (((ContinuousLinearMap.restrictScalarsL ℂ (Fiber r) (Fiber r) ℝ ℝ).contMDiff.comp
        ha).clm_apply ih).congr ?_
      intro g
      rw [← generate e hi]
      exact (exterior_covers e j g).2.1 _ _ _
  rw [← expandFiber w]
  simp only [map_sum,map_smul]
  exact contMDiff_finsetSum fun s _ =>
    (w s • ContinuousLinearMap.id ℝ (Fiber r)).contMDiff.comp (basis s)

def projector (r : ℕ) (z : ℂ) : Module.End ℂ (Fiber r) :=
  (2 : ℂ)⁻¹ • (LinearMap.id + z • (grading r).toLinearMap)

lemma projector_apply (z : ℂ) (v : Fiber r) :
    projector r z v = (2 : ℂ)⁻¹ • (v + z • grading r v) := rfl

lemma grade_sq (v : Fiber r) : grading r (grading r v) = v := by
  ext s
  rw [BottKoszul.grade_val,BottKoszul.grade_val,← mul_assoc,← mul_pow]
  simp

lemma grade_project {z : ℂ} (hz : z * z = 1) (v : Fiber r) :
    grading r (projector r z v) = z • projector r z v := by
  rw [projector_apply,map_smul,map_add,map_smul,grade_sq,smul_comm z,
    smul_add z,smul_smul z z,hz,one_smul,add_comm]

lemma project_fixed {z : ℂ} (hz : z * z = 1) {v : Fiber r} (hv : grading r v = z • v) :
    projector r z v = v := by
  rw [projector_apply,hv,smul_smul,hz,one_smul,← two_smul ℂ v,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

variable {U : Manifold} [MulAction K.G U] (hj : SmoothOrth (K := K) j)

def space (U : Manifold) [MulAction K.G U] (hj : SmoothOrth (K := K) j)
    {z : ℂ} (hz : z * z = 1) : ImageData K.G.model K.G U (Fiber r) where
  P _ := projector r z
  R := {
    toFun g := (exterior e j g).toLinearEquiv.toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [_root_.map_mul]; rfl }
  idem _ _ := project_fixed hz (grade_project hz _)
  smooth _ := contMDiff_const
  orbit := smooth_lift e j hj
  comm := by
    intro g x v
    change projector r z (exterior e j g v) = exterior e j g (projector r z v)
    rw [projector_apply,projector_apply,(exterior_covers e j g).2.2,map_smul,map_add,map_smul]


lemma space_frame (U : Manifold) [MulAction K.G U] (hj : SmoothOrth (K := K) j)
    {z : ℂ} (hz : z * z = 1) :
    frame (space e j U hj hz).bundle (space e j U hj hz).read z := by
  let D := space e j U hj hz
  have fixed (x : U) (w : Fiber r) (hw : grading r w = z • w) :
      D.read x (D.write x w) = w := (D.read_write x w).trans (project_fixed hz hw)
  refine ⟨fun x => ⟨(show Function.LeftInverse (D.write x) (D.read x) from
    D.write_read x).injective,?_⟩,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨v,rfl⟩
      change grading r (D.read x v) = z • D.read x v
      have he : projector r z (D.read x v) = D.read x v := D.fixed x v
      exact (congrArg (grading r) he.symm).trans
        ((grade_project hz _).trans (congrArg (z • ·) he))
    · intro h
      exact ⟨D.write x w,fixed x w h⟩
  · intro u v
    refine ContinuousOn.congr (f := fun _ => projector r z ((ImageData.coord (Fiber r)).symm v)) continuousOn_const ?_
    intro x _
    change (ImageData.coord (Fiber r)).symm (D.bundle.project x v).val = _
    rw [D.project_val,LinearEquiv.symm_apply_apply]
    rfl
  · intro w hw
    refine ⟨fun x => D.write x w,fun x => fixed x w hw,fun u => ?_⟩
    refine ContinuousOn.congr (f := fun _ => ImageData.coord (Fiber r) w) continuousOn_const ?_
    intro x _
    exact (ImageData.coord (Fiber r)).symm.injective
      ((fixed x w hw).trans ((ImageData.coord (Fiber r)).symm_apply_apply w).symm)

section Rays
open BottTrace
variable (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V)

def momentum (x : U) (ξ : Cotangent U x) : V :=
  let L := f.mfderivToContinuousLinearEquiv (by simp) x
  (metricDual V).symm (ξ.comp L.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap

lemma cot_momentum (x : U) (ξ : Cotangent U x) : cot f x (momentum f x ξ) = ξ := by
  let L := f.mfderivToContinuousLinearEquiv (by simp) x
  ext v
  change metricDual V ((metricDual V).symm _) (L v) = ξ v
  erw [(metricDual V).apply_symm_apply]
  exact congrArg ξ (L.symm_apply_apply v)

lemma momentum_cot (x : U) (w : V) : momentum f x (cot f x w) = w := by
  let L := f.mfderivToContinuousLinearEquiv (by simp) x
  apply (metricDual V).injective
  unfold momentum
  erw [(metricDual V).apply_symm_apply]
  ext v
  exact congrArg (metricDual V w) (L.apply_symm_apply v)

lemma cot_zero (x : U) : cot f x 0 = 0 := by
  ext v
  change metricDual V 0 _ = 0
  rw [map_zero]; rfl

lemma momentum_smul (x : U) (t : ℝ) (ξ : Cotangent U x) :
    momentum f x (t • ξ) = t • momentum f x ξ := by
  have he : cot f x (t • momentum f x ξ) = t • ξ := by
    ext v
    change metricDual V (t • momentum f x ξ) _ = t * ξ v
    rw [map_smulₛₗ]
    exact congrArg (t * ·) (LinearMap.congr_fun (cot_momentum f x ξ) v)
  rw [← he,momentum_cot]

lemma inverse_tangent (x : U) (v : V) :
    (f.mfderivToContinuousLinearEquiv (by simp) x).symm v =
      (mfderiv 𝓘(ℝ,V) U.model f.symm (f x) v : Model U) := by
  let L := f.mfderivToContinuousLinearEquiv (by simp) x
  obtain ⟨w,rfl⟩ := L.surjective v
  have h := mfderiv_comp x (f.symm.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x)
  rw [show f.symm ∘ f = id from funext f.symm_apply_apply,mfderiv_id] at h
  exact (L.symm_apply_apply w).trans (DFunLike.congr_fun h w)

lemma momentum_coord (x : U) (ξ : Cotangent U x) (v : V) :
    ⟪momentum f x ξ,v⟫_ℝ = ξ (mfderiv 𝓘(ℝ,V) U.model f.symm (f x) v) := by
  change metricDual V (momentum f x ξ) v = _
  unfold momentum
  erw [(metricDual V).apply_symm_apply]
  exact congrArg ξ (inverse_tangent f x v)

lemma inverse_field (v : V) :
    Continuous (fun x : U => (⟨x,mfderiv 𝓘(ℝ,V) U.model f.symm (f x) v⟩ :
      TangentBundle U.model U)) := by
  let t := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V)
  have c : Continuous (fun x : U => t.symm (f x,v)) :=
    t.symm.continuous.comp (f.continuous.prodMk continuous_const)
  refine ((f.symm.contMDiff.continuous_tangentMap (by simp)).comp c).congr ?_
  intro x
  exact congrArg (fun y : U => (⟨y,mfderiv 𝓘(ℝ,V) U.model f.symm (f x) v⟩ :
    TangentBundle U.model U)) (f.symm_apply_apply x)

lemma momentum_cont (a : U) :
    ContinuousOn (fun p : U × (Fin U.dim → ℝ) => momentum f p.1 (cov a p.1 p.2))
      (chartDomain a ×ˢ univ) := by
  let h := trivializationAt (Model U) (TangentSpace U.model) a
  let t (v : V) (x : U) := (⟨x,mfderiv 𝓘(ℝ,V) U.model f.symm (f x) v⟩ :
      TangentBundle U.model U)
  have ht (v : V) : ContinuousOn (fun x => (h (t v x)).2) (chartDomain a) := by
    apply ContinuousOn.snd
    refine h.continuousOn.comp (inverse_field f v).continuousOn ?_
    intro x hx
    apply h.mem_source.mpr
    unfold h
    rw [TangentBundle.trivializationAt_baseSet]
    rwa [chartDomain,extChartAt_source] at hx
  let b := stdOrthonormalBasis ℝ V
  have hc (v : V) : ContinuousOn (fun p : U × (Fin U.dim → ℝ) =>
      ⟪momentum f p.1 (cov a p.1 p.2),v⟫_ℝ) (chartDomain a ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun p => ∑ i, (h (t v p.1)).2 i * p.2 i)
      (continuousOn_finsetSum _ fun i _ => ?_) ?_
    · exact ((continuous_apply i).comp_continuousOn
        ((ht v).comp continuousOn_fst fun _ hp => hp.1)).mul
          ((continuous_apply i).comp continuous_snd).continuousOn
    · exact fun p hp => (momentum_coord f p.1 _ v).trans (LocalApprox.cov_eval a _ hp.1 _ _)
  refine ContinuousOn.congr (f := fun p => ∑ i, ⟪momentum f p.1 (cov a p.1 p.2),b i⟫_ℝ • b i)
    (continuousOn_finsetSum _ fun i _ => (hc (b i)).smul continuousOn_const) ?_
  intro p _
  simpa only [OrthonormalBasis.repr_apply_apply,real_inner_comm (b _)] using
    (b.sum_repr (momentum f p.1 (cov a p.1 p.2))).symm


def radial (l : ℝ) (v : V) : V := (l / ‖v‖) • v

lemma radial_scale (l : ℝ) (v : V) {t : ℝ} (ht : 0 < t) :
    radial l (t • v) = radial l v := by
  unfold radial
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ ht.ne']

lemma radial_nonzero {v : V} (hv : v ≠ 0) : radial 1 v ≠ 0 :=
  smul_ne_zero (div_ne_zero one_ne_zero (norm_ne_zero_iff.mpr hv)) hv

lemma radial_cont {P : Type} [TopologicalSpace P] {W : Set P} {l : P → ℝ} {v : P → V}
    (hl : ContinuousOn l W) (hv : ContinuousOn v W) (h : ∀ p ∈ W, l p = 0 ∨ v p ≠ 0) :
    ContinuousOn (fun p => radial (l p) (v p)) W := by
  intro p hp
  by_cases hn : v p = 0
  · have he := (h p hp).resolve_right (not_not.mpr hn)
    unfold ContinuousWithinAt
    simp only [radial,he,zero_div,zero_smul]
    apply squeeze_zero_norm (a := fun q => |l q|)
    · intro q
      by_cases hq : v q = 0
      · simp [hq]
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_norm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq)]
    · simpa only [he,abs_zero] using (hl p hp).abs.tendsto
  · exact ((hl p hp).div (hv p hp).norm (norm_ne_zero_iff.mpr hn)).smul (hv p hp)

lemma momentum_ne (x : U) {ξ : Cotangent U x} (hn : ξ ≠ 0) :
    momentum f x ξ ≠ 0 := by
  intro h
  apply hn
  rw [← cot_momentum f x ξ,h,cot_zero]

variable [ContMDiffSMul K.G.model U.model ∞ K.G U]
    (hf : ∀ (g : K.G) x, f (g • x) = j g (f x))

include hf in
lemma momentum_push (g : K.G) (x : U) (ξ : Cotangent U x) :
    momentum f (g⁻¹ • x) (Excision.push (backMap K.G.model g) x ξ) =
      j g⁻¹ (momentum f x ξ) := by
  let i := backMap (M := U) K.G.model g
  let L := (j g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  have he : f ∘ i.f = L ∘ f := funext (hf g⁻¹)
  have hc : Excision.push i x ξ = cot f (i.f x) (j g⁻¹ (momentum f x ξ)) := by
    ext v
    obtain ⟨w,rfl⟩ := (i.regular x).2 v
    rw [BottTrace.push_eval]
    change ξ w = ⟪j g⁻¹ (momentum f x ξ),
      mfderiv U.model 𝓘(ℝ,V) f (i.f x) (mfderiv U.model U.model i.f x w)⟫_ℝ
    have hh := mfderiv_comp x (f.mdifferentiable (by simp) (i.f x))
      (i.smooth.mdifferentiable (by simp) x)
    rw [he,mfderiv_comp x L.hasMFDerivAt.mdifferentiableAt (f.mdifferentiable (by simp) x),
      L.hasMFDerivAt.mfderiv] at hh
    rw [show (mfderiv U.model 𝓘(ℝ,V) f (i.f x) (mfderiv U.model U.model i.f x w) : V) =
      j g⁻¹ (mfderiv U.model 𝓘(ℝ,V) f x w) from DFunLike.congr_fun hh.symm w]
    erw [(j g⁻¹).inner_map_map]
    exact (LinearMap.congr_fun (cot_momentum f x ξ) w).symm
  exact (congrArg (momentum f (i.f x)) hc).trans (momentum_cot f _ _)
end Rays

section Model
variable [ContMDiffSMul K.G.model U.model ∞ K.G U]
    (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V)
    (hf : ∀ (g : K.G) x, f (g • x) = j g (f x))

abbrev plus (U : Manifold) [MulAction K.G U] (hj : SmoothOrth (K := K) j) :=
  space e j U hj (z := 1) (by simp)
abbrev minus (U : Manifold) [MulAction K.G U] (hj : SmoothOrth (K := K) j) :=
  space e j U hj (z := -1) (by simp)

def symbol (hj : SmoothOrth (K := K) j) (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (l : ℝ) :
    (plus e j U hj).bundle.Symb (minus e j U hj).bundle :=
  fun x ξ => ((minus e j U hj).write x).comp
    ((bott e (f x) (radial l (momentum f x ξ))).toLinearMap.comp ((plus e j U hj).read x))

lemma plus_range (x : U) : Set.range ((plus e j U hj).read x) = {w | grading r w = w} := by
  simpa only [one_smul] using
    ((space_frame e j U hj (z := 1) (by simp)).1 x).2

lemma minus_range (x : U) : Set.range ((minus e j U hj).read x) = {w | grading r w = -w} := by
  simpa only [neg_one_smul] using
    ((space_frame e j U hj (z := -1) (by simp)).1 x).2

lemma read_symbol (l : ℝ) (x : U) (ξ : Cotangent U x) (v : (plus e j U hj).bundle.fiber x) :
    (minus e j U hj).read x (symbol e j hj f l x ξ v) =
      bott e (f x) (radial l (momentum f x ξ)) ((plus e j U hj).read x v) := by
  let w := (plus e j U hj).read x v
  have hw : grading r w = w := (show w ∈ {z | grading r z = z} by
    rw [← plus_range e j hj x]; exact ⟨v,rfl⟩)
  unfold symbol
  rw [LinearMap.comp_apply,ImageData.read_write]
  refine project_fixed (z := -1) (by simp) ?_
  change grading r (bott e _ _ w) = (-1:ℂ) • bott e _ _ w
  rw [BottKoszul.oddSymbol,hw,neg_one_smul]

lemma symbol_iso (x : U) (l : ℝ) (ξ : Cotangent U x)
    (h : Edge {x | f x = 0} x l ξ) : Function.Bijective (symbol e j hj f l x ξ) := by
  have hn : f x ≠ 0 ∨ radial l (momentum f x ξ) ≠ 0 := by
    rcases h.2.1 with he | he
    · subst l
      exact Or.inr (radial_nonzero (momentum_ne f x (h.2.2.resolve_left one_ne_zero)))
    · exact Or.inl he
  have hi := (BottKoszul.normalResult e (f x) (radial l (momentum f x ξ))).2.2.2 hn
  rw [← plus_range e j hj x,← minus_range e j hj x] at hi
  constructor
  · intro v w hv
    apply ((space_frame e j U hj (z := 1) (by simp)).1 x).1
    exact hi.2.1 ⟨v,rfl⟩ ⟨w,rfl⟩ (by rw [← read_symbol,← read_symbol,hv])
  · intro w
    obtain ⟨y,⟨v,rfl⟩,hy⟩ := hi.2.2 (show (minus e j U hj).read x w ∈
      Set.range ((minus e j U hj).read x) from ⟨w,rfl⟩)
    refine ⟨v,((space_frame e j U hj (z := -1) (by simp)).1 x).1 ?_⟩
    exact (read_symbol e j hj f l x ξ v).trans hy

section Abstract
variable (D T : ImageData K.G.model K.G U (Fiber r))
    (σ : ℝ → D.bundle.Symb T.bundle)
    (hs : ∀ l x ξ v, T.read x (σ l x ξ v) =
      bott e (f x) (radial l (momentum f x ξ)) (D.read x v))
    (hD : ∀ g v, D.R g v = exterior e j g v)
    (hT : ∀ g v, T.R g v = exterior e j g v)

include hf hs hD hT in
lemma invariant_aux (g : K.G) (x : U) (l : ℝ) (ξ : Cotangent U x) :
    symbolOrbit D.action T.action (σ l) g x ξ = σ l x ξ := by
  let w := g⁻¹ • x
  let η := Excision.push (backMap K.G.model g) x ξ
  apply LinearMap.ext
  intro v
  let u := inverseAct D.action g x v
  have hu : exterior e j g (D.read w u) = D.read x v :=
    (hD g _).symm.trans <| (D.read_move g x u).symm.trans
      (congrArg (D.read x) (Control.act_inverseAct D.action g x v))
  apply (show Function.LeftInverse (T.write x) (T.read x) from T.write_read x).injective
  change T.read x (T.move g x (σ l w η u)) =
    T.read x (σ l x ξ v)
  rw [T.read_move,hT]
  change exterior e j g (T.read w (σ l w η u)) = _
  refine (congrArg (exterior e j g) (hs l w η u)).trans
    (((exterior_covers e j g).2.1 _ _ _).trans (Eq.trans ?_ (hs l x ξ v).symm))
  have hx : j g (f w) = f x := by unfold w; rw [← hf,smul_inv_smul]
  have hy : j g (radial l (momentum f w η)) = radial l (momentum f x ξ) := by
    unfold w η radial
    rw [momentum_push j f hf,LinearIsometryEquiv.norm_map,map_smul]
    rw [← show (j (g*g⁻¹)) (momentum f x ξ) = j g (j g⁻¹ (momentum f x ξ))
          by rw [_root_.map_mul]; rfl,mul_inv_cancel,map_one]
    rfl
  rw [hx,hy,hu]


lemma local_cont (a : U) (w : Fiber r)
    (W : Set (ℝ × U × ℝ × (Fin U.dim → ℝ)))
    (hW : ∀ p ∈ W, p.2.1 ∈ chartDomain a ∧
      Edge {x | f x = 0} p.2.1 p.2.2.1 (cov a p.2.1 p.2.2.2)) :
    ContinuousOn (fun p => ImageData.coord (Fiber r) (bott e (f p.2.1)
      (radial p.2.2.1 (momentum f p.2.1 (cov a p.2.1 p.2.2.2))) w)) W := by
  let proj := fun p : ℝ × U × ℝ × (Fin U.dim → ℝ) => (p.2.1,p.2.2.2)
  have hp : Continuous proj := continuous_snd.fst.prodMk continuous_snd.snd.snd
  have hm := (momentum_cont f a).comp (hp.continuousOn (s := W))
    (fun p h => ⟨(hW p h).1,trivial⟩)
  have hr := radial_cont continuous_snd.snd.fst.continuousOn hm
    (fun p hp => (hW p hp).2.2.2.imp_right (momentum_ne f _))
  have hb := (smooth_bott e).continuous.comp_continuousOn
    ((f.continuous.comp continuous_snd.fst).continuousOn.prodMk hr)
  exact ((ImageData.coord (Fiber r)).toLinearMap.toContinuousLinearMap.continuous.comp_continuousOn
    (hb.clm_apply (continuousOn_const (c := w))))

include hs in
lemma symbol_coord (hP : ∀ x, D.P x = projector r 1) (x : U) (l : ℝ) (ξ : Cotangent U x)
    (v : Fin (Module.finrank ℂ (Fiber r)) → ℂ) :
    (σ l x ξ (D.bundle.project x v)).val = ImageData.coord (Fiber r)
      (bott e (f x) (radial l (momentum f x ξ))
        (projector r 1 ((ImageData.coord (Fiber r)).symm v))) := by
  let C := ImageData.coord (Fiber r)
  let w := projector r 1 (C.symm v)
  change (σ l x ξ (D.bundle.project x v)).val =
    C (bott e (f x) (radial l (momentum f x ξ)) w)
  apply C.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change T.read x (σ l x ξ (D.bundle.project x v)) = _
  rw [hs]
  have he : D.read x (D.bundle.project x v) = w := by
    change C.symm (D.bundle.project x v).val = _
    rw [D.project_val,hP]
    exact C.symm_apply_apply _
  rw [he]

include hs in
lemma cont_aux (hP : ∀ x, D.P x = projector r 1) :
    ContinuousSeam {x | f x = 0} (fun _ => σ) := by
  intro a v
  let W := {p : ℝ × U × ℝ × (Fin U.dim → ℝ) | p.1 ∈ Icc (0:ℝ) 1 ∧
    p.2.1 ∈ operatorPatch D.bundle.B T.bundle.B a ∧
    Edge {x | f x = 0} p.2.1 p.2.2.1 (cov a p.2.1 p.2.2.2)}
  have hc := local_cont e f a (projector r 1 ((ImageData.coord (Fiber r)).symm v))
    W (fun _ hp => ⟨hp.2.1.1.1,hp.2.2⟩)
  exact hc.congr (fun p _ => symbol_coord e f D T σ hs hP p.2.1 p.2.2.1 _ v)

end Abstract

include hf in
lemma symbol_invariant (g : K.G) (x : U) (l : ℝ) (ξ : Cotangent U x) :
    symbolOrbit (plus e j U hj).action (minus e j U hj).action (symbol e j hj f l) g x ξ =
      symbol e j hj f l x ξ :=
  invariant_aux e j f hf _ _ _ (read_symbol e j hj f) (fun _ _ => rfl) (fun _ _ => rfl) g x l ξ

lemma symbol_cont : ContinuousSeam {x | f x = 0} (fun _ => symbol e j hj f) :=
  cont_aux e f (plus e j U hj) (minus e j U hj) _ (read_symbol e j hj f) (fun _ => rfl)

def seam (hj : SmoothOrth (K := K) j) (hf : ∀ (g : K.G) x, f (g • x) = j g (f x)) :
    Seam (plus e j U hj).action (minus e j U hj).action where
  K := {x | f x = 0}
  compact := by
    have he : {x | f x = 0} = {f.symm 0} := by
      ext x
      exact f.toEquiv.apply_eq_iff_eq_symm_apply
    rw [he]
    exact isCompact_singleton
  stable := by
    intro g x hx
    change f (g • x) = 0
    rw [hf,show f x = 0 from hx,map_zero]
  s := symbol e j hj f
  continuous := symbol_cont e j hj f
  iso := symbol_iso e j hj f
  rays := by
    intro x l ξ _ t ht
    unfold symbol
    rw [momentum_smul,radial_scale _ _ ht]
  center := by
    intro x _ ξ
    simp only [symbol,radial,zero_div,zero_smul]
  invariant g x l ξ _ := symbol_invariant e j hj f hf g x l ξ

include hf in
theorem model : traceModel e (K := K) j (seam e j f hj hf) := by
  refine ⟨f,_,_,exterior e j,hf,space_frame e j U hj (z := 1) (by simp),
    space_frame e j U hj (z := -1) (by simp),
    fun g => (exterior_covers e j g).1, fun g => (exterior_covers e j g).2.1,
    (plus e j U hj).read_move,(minus e j U hj).read_move,rfl,?_⟩
  intro x l η _ _ v
  have h := read_symbol e j hj f l x (BottTrace.cot f x η) v
  rw [momentum_cot] at h
  exact h
end Model
end Local

section Covectors
open Vertical BottTrace
open scoped InnerProductSpace
variable {X Y L : Manifold}
  {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
  (f : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁)
  (g : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂)
  (A : (V₁ × V₂) ≃ₗ[ℝ] V)
  (hA : ∀ x y, ⟪A x,A y⟫_ℝ = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ)

lemma cot_deriv (u : L ≃ₘ^∞⟮L.model,𝓘(ℝ,V)⟯ V) (η : V) (x : L) (v : Tangent L x) :
    cot u x η v = mfderiv L.model 𝓘(ℝ,ℝ) ((metricDual V η) ∘ u) x v := by
  rw [mfderiv_comp x (metricDual V η).hasMFDerivAt.mdifferentiableAt
    (u.mdifferentiable (by simp) x),(metricDual V η).hasMFDerivAt.mfderiv]
  rfl

include hA in
lemma cot_sum (x : L) (v : Tangent L x) (ξ : V₁) (η : V₂) :
    let w := mfderiv L.model (X.model.prod Y.model) e x v
    cot (sumChart e f g A) x (A (ξ,η)) v =
      cot f (e x).1 ξ w.1 + cot g (e x).2 η w.2 := by
  let a := (metricDual V₁ ξ) ∘ f
  let b := (metricDual V₂ η) ∘ g
  let l := Prod.fst ∘ e
  let m := Prod.snd ∘ e
  have he : metricDual V (A (ξ,η)) ∘ sumChart e f g A = (a ∘ l) + (b ∘ m) :=
    funext fun t => hA (ξ,η) (f (e t).1,g (e t).2)
  have ha : MDifferentiable X.model 𝓘(ℝ,ℝ) a :=
    (metricDual V₁ ξ).contMDiff.mdifferentiable (n := ∞) (by simp) |>.comp (f.mdifferentiable (by simp))
  have hb : MDifferentiable Y.model 𝓘(ℝ,ℝ) b :=
    (metricDual V₂ η).contMDiff.mdifferentiable (n := ∞) (by simp) |>.comp (g.mdifferentiable (by simp))
  have de := e.mdifferentiable (by simp)
  have dl : MDifferentiable L.model X.model l := mdifferentiable_fst.comp de
  have dm : MDifferentiable L.model Y.model m := mdifferentiable_snd.comp de
  dsimp only
  rw [cot_deriv,he,mfderiv_add ((ha.comp dl) x) ((hb.comp dm) x)]
  erw [mfderiv_comp x (ha _) (dl x),mfderiv_comp x (hb _) (dm x)]
  unfold l m
  erw [mfderiv_comp x mdifferentiableAt_fst (de x),
    mfderiv_comp x mdifferentiableAt_snd (de x),mfderiv_fst,mfderiv_snd]
  erw [cot_deriv,cot_deriv]
  rfl
variable (J : ProductAction d) (a : D01_02.Inclusion X d.X) (b : D01_02.Inclusion Y d.F)

lemma push_pair (x : L) (ξ : Cotangent L x) (v : Tangent X (e x).1) (w : Tangent Y (e x).2) :
    let ζ := Excision.push (productInclusion J e a b) x ξ
    let l := a.f (e x).1
    let m := b.f (e x).2
    HorizontalCov d.Z J.i l m ζ (mfderiv X.model d.X.model a.f (e x).1 v) +
      VerticalCov d.Z (d.P.sec J.i l) m ζ (mfderiv Y.model d.F.model b.f (e x).2 w) =
      ξ ((e.mfderivToContinuousLinearEquiv (by simp) x).symm (v,w)) := by
  let ζ := Excision.push (productInclusion J e a b) x ξ
  let E := e.mfderivToContinuousLinearEquiv (by simp) x
  let q := E.symm (v,w)
  have hd := (a.smooth.prodMap b.smooth).mdifferentiable (by simp)
  have h := push_eval (productInclusion J e a b) x ξ q
  change ζ (mfderiv L.model d.M.model (globalChart J ∘ Prod.map a.f b.f ∘ e) x q) = _ at h
  erw [mfderiv_comp x ((globalChart J).mdifferentiable (by simp) _)
      ((hd.comp (e.mdifferentiable (by simp))) x),
      mfderiv_comp x (hd _) (e.mdifferentiable (by simp) x),
      mfderiv_prodMap (a.smooth.mdifferentiable (by simp) _) (b.smooth.mdifferentiable (by simp) _),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at h
  have he : mfderiv L.model (X.model.prod Y.model) e x q = (v,w) := E.apply_symm_apply _
  let F := fun t : Tangent X (e x).1 × Tangent Y (e x).2 =>
    ζ (mfderiv (d.X.model.prod d.F.model) d.M.model (d.Z.enter J.i)
      (a.f (e x).1,b.f (e x).2)
      (mfderiv X.model d.X.model a.f (e x).1 t.1,mfderiv Y.model d.F.model b.f (e x).2 t.2))
  have h' : F (v,w) = ξ q := (congrArg F he.symm).trans h
  exact (LiftBundleGeometry.Results.pullback_split d.Z J.i (a.f (e x).1)
    (in_chart J _) (b.f (e x).2) ζ (mfderiv X.model d.X.model a.f (e x).1 v)
    (mfderiv Y.model d.F.model b.f (e x).2 w)).symm.trans h'

include hA in
lemma split_sum (x : L) (ξ : V₁) (η : V₂) :
    let ζ := Excision.push (productInclusion J e a b) x (cot (sumChart e f g A) x (A (ξ,η)))
    let l := a.f (e x).1
    let m := b.f (e x).2
    HorizontalCov d.Z J.i l m ζ = Excision.push a (e x).1 (cot f (e x).1 ξ) ∧
    VerticalCov d.Z (d.P.sec J.i l) m ζ = Excision.push b (e x).2 (cot g (e x).2 η) := by
  let E := e.mfderivToContinuousLinearEquiv (by simp) x
  have h (v : Tangent X (e x).1) (w : Tangent Y (e x).2) :=
    (push_pair e J a b x (cot (sumChart e f g A) x (A (ξ,η))) v w).trans
      (cot_sum e f g A hA x (E.symm (v,w)) ξ η)
  constructor
  · ext u
    obtain ⟨v,rfl⟩ := (a.regular _).2 u
    rw [push_eval]
    have hv := h v 0
    have he : mfderiv L.model (X.model.prod Y.model) e x (E.symm (v,0)) = (v,0) :=
      E.apply_symm_apply _
    erw [he] at hv
    erw [map_zero (cot g (e x).2 η),add_zero,map_zero,map_zero,add_zero] at hv
    exact hv
  · ext u
    obtain ⟨w,rfl⟩ := (b.regular _).2 u
    rw [push_eval]
    have hw := h 0 w
    have he : mfderiv L.model (X.model.prod Y.model) e x (E.symm (0,w)) = (0,w) :=
      E.apply_symm_apply _
    erw [he] at hw
    erw [map_zero (cot f (e x).1 ξ),zero_add,map_zero,map_zero,zero_add] at hw
    exact hw
end Covectors

section SumInput
open D01_03
variable {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : CompactGroup}
  {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
  {j : K.G →* (V ≃ₗᵢ[ℝ] V)}

lemma smooth_sum (h₁ : SmoothOrth (K := K) j₁) (h₂ : SmoothOrth (K := K) j₂)
    (A : (V₁ × V₂) ≃ₗ[ℝ] V)
    (ha : ∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y))) : SmoothOrth (K := K) j := by
  let B := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContMDiff (K.G.model.prod 𝓘(ℝ,V)) 𝓘(ℝ,V₁) ∞ (fun p : K.G × V => (A.symm p.2).1) :=
    ((ContinuousLinearMap.fst ℝ V₁ V₂).comp B).contMDiff.comp contMDiff_snd
  have hR : ContMDiff (K.G.model.prod 𝓘(ℝ,V)) 𝓘(ℝ,V₂) ∞ (fun p : K.G × V => (A.symm p.2).2) :=
    ((ContinuousLinearMap.snd ℝ V₁ V₂).comp B).contMDiff.comp contMDiff_snd
  refine (A.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
    ((h₁.comp (contMDiff_fst.prodMk hL)).prodMk_space
      (h₂.comp (contMDiff_fst.prodMk hR)))).congr ?_
  intro p
  exact ((ha p.1 (A.symm p.2).1 (A.symm p.2).2).trans
    (congrArg (j p.1) (A.apply_symm_apply p.2))).symm
end SumInput

section Comparison
open Vertical D01_03
open scoped InnerProductSpace TensorProduct
variable {X Y L : Manifold}
  {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n r : ℕ} {K : CompactGroup}
  {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
  {j : K.G →* (V ≃ₗᵢ[ℝ] V)}
  (e₁ : OrthonormalBasis (Fin m) ℝ V₁)
  (e₂ : OrthonormalBasis (Fin n) ℝ V₂)
  (e : OrthonormalBasis (Fin r) ℝ V)
  (A : (V₁ × V₂) ≃ₗ[ℝ] V)
  (ha : ∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y)))
  (h : Comparison A)

/- Both rays are scaled by the inverse of the *total* length. This formula
also holds when one or both momentum coordinates vanish. -/
include h ha in
lemma tensor_action :
    ∃ T : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber r,
      (∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b)) ∧
      (∀ k a b, Local.exterior e j k (T (a ⊗ₜ[ℂ] b)) =
        T (Local.exterior e₁ j₁ k a ⊗ₜ[ℂ] Local.exterior e₂ j₂ k b)) ∧
      ∀ (l : ℝ) (x : V₁) (y : V₂) (ξ : V₁) (η : V₂) a b, let s := l / ‖A (ξ,η)‖;
        bott e (A (x,y)) (Local.radial l (A (ξ,η))) (T (a ⊗ₜ[ℂ] b)) =
          T (bott e₁ x (s • ξ) a ⊗ₜ[ℂ] b) +
          T (grading m a ⊗ₜ[ℂ] bott e₂ y (s • η) b) := by
  obtain ⟨T,ht,he⟩ := h e₁ e₂ e
  refine ⟨T,fun a b => (ht a b).1,?_,?_⟩
  · intro k
    have h₁ := Local.exterior_covers e₁ j₁ k
    have h₂ := Local.exterior_covers e₂ j₂ k
    have h₃ := Local.exterior_covers e j k
    exact he _ _ _ (ha k) _ _ _ h₁.1 h₂.1 h₃.1 h₁.2.1 h₂.2.1 h₃.2.1
  · intro l x y ξ η a b s
    have hs : Local.radial l (A (ξ,η)) = A (s • ξ,s • η) := (map_smul A s (ξ,η)).symm
    rw [hs]
    exact (ht a b).2 _ _ _ _
end Comparison

section Models
open D01_03
variable {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {j₁ : J.group.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : J.group.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
  {j : J.group.G →* (V ≃ₗᵢ[ℝ] V)}
  {Z : LinearAction J.z c.fourth.total}

theorem local_sum (W : GridSeam J p Z)
    (h₁ : SmoothOrth (K := J.group) j₁) (h₂ : SmoothOrth (K := J.group) j₂)
    (A : (V₁ × V₂) ≃ₗ[ℝ] V)
    (ha : ∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y)))
    (hX : BottProductData.Geometry J.e J.e' d.α j₁)
    (hY : BottProductData.Geometry J.f J.f' d.β j₂) :
    letI := W.base
    letI := W.smooth
    ∃ (r : ℕ) (e : OrthonormalBasis (Fin r) ℝ V)
      (U : Manifold) (_ : MulAction J.group.G U)
      (_ : ContMDiffSMul J.group.G.model U.model ∞ J.group.G U)
      (D T : Psi.Summand U) (a : Equivariant.SummandAction (G := J.group.G) J.group.G.model D)
      (b : Equivariant.SummandAction (G := J.group.G) J.group.G.model T) (u : Seam a b),
      traceModel e (K := J.group) j u ∧
      ∃ i : D01_02.Inclusion U d.M, (∀ (g : J.group.G) x, i.f (g • x) = g • i.f x) := by
  letI := W.base
  letI := W.smooth
  obtain ⟨_,_,_,_,_,_,_,_,X,mX,rX,_,_,_,_,_,_,⟨f,_,_,_,hf,_⟩,_,a,ha',_⟩ := hX
  obtain ⟨_,_,_,_,_,_,_,_,Y,mY,rY,_,_,_,_,_,_,⟨g,_,_,_,hg,_⟩,_,b,hb',_⟩ := hY
  obtain ⟨U,⟨e⟩⟩ := local_chart f g
  let u := BottProductData.Images.standard J.group X
  let v := BottProductData.Images.standard J.group Y
  let z := BottProductData.diagonal u v e.symm
  letI := BottProductData.base z
  letI := BottProductData.regular z
  have he : ∀ (k : J.group.G) x, sumChart e f g A (k • x) = j k (sumChart e f g A x) :=
    sumChart_equivariant u v e f g A hf hg ha
  have hj := smooth_sum h₁ h₂ A ha
  refine ⟨_,stdOrthonormalBasis ℝ V,U,inferInstance,inferInstance,_,_,_,_,_,
    Local.model _ j hj _ he,productInclusion J e a b,?_⟩
  intro k x
  rw [W.agrees]
  exact product_equivariant J e a b u v ha' hb' k x

end Models

namespace Graded
open Vertical Local
open BottTrace (parity)
open scoped TensorProduct
set_option maxHeartbeats 1000000
variable {m n r : ℕ} {z : ℂ}

def cut (m : ℕ) (hz : z * z = 1) : Fiber m →ₗ[ℂ] parity m z :=
  (projector m z).codRestrict _ fun v => sub_eq_zero.mpr (grade_project hz v)

lemma cut_fixed (hz : z * z = 1) (v : parity m z) : cut m hz v.val = v :=
  Subtype.ext (project_fixed hz (sub_eq_zero.mp v.property))

lemma cut_other (hz : z * z = 1) (v : parity m (-z)) : cut m hz v.val = 0 := by
  apply Subtype.ext
  change projector m z v.val = 0
  have h : grading m v.val = -z • v.val := sub_eq_zero.mp v.property
  rw [projector_apply,h,neg_smul,smul_neg,smul_smul,hz,one_smul,add_neg_cancel,smul_zero]

abbrev Pair (m n : ℕ) (z : ℂ) :=
  ((parity m 1) ⊗[ℂ] (parity n z)) × ((parity m (-1)) ⊗[ℂ] (parity n (-z)))

def combine (m n : ℕ) (z : ℂ) : Pair m n z →ₗ[ℂ] (Fiber m ⊗[ℂ] Fiber n) :=
  (TensorProduct.map (parity m 1).subtype (parity n z).subtype).coprod
    (TensorProduct.map (parity m (-1)).subtype (parity n (-z)).subtype)

def separate (m n : ℕ) (hz : z * z = 1) : (Fiber m ⊗[ℂ] Fiber n) →ₗ[ℂ] Pair m n z :=
  (TensorProduct.map (cut m (z := 1) (by simp)) (cut n hz)).prod
    (TensorProduct.map (cut m (z := -1) (by simp)) (cut n (z := -z) (by simpa using hz)))

lemma left (hz : z * z = 1) (v : Pair m n z) :
    separate m n hz (combine m n z v) = v := by
  rcases v with ⟨u,w⟩
  have h₁ : separate m n hz
      (TensorProduct.map (parity m 1).subtype (parity n z).subtype u) = (u,0) := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,Prod.mk_add_mk,zero_add]
    | tmul x y =>
      have h : cut m (z := -1) (by simp) x.val = 0 := by
        apply Subtype.ext
        have hx : grading m x.val = (1 : ℂ) • x.val := sub_eq_zero.mp x.property
        change projector m (-1) x.val = 0
        rw [projector_apply,hx,one_smul,neg_one_smul,add_neg_cancel,smul_zero]
      simp only [separate,Function.prod,LinearMap.prod_apply,TensorProduct.map_tmul,
        Submodule.subtype_apply,cut_fixed,h,TensorProduct.zero_tmul]
  have h₂ : separate m n hz
      (TensorProduct.map (parity m (-1)).subtype (parity n (-z)).subtype w) = (0,w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,Prod.mk_add_mk,zero_add]
    | tmul x y =>
      simp only [separate,Function.prod,LinearMap.prod_apply,TensorProduct.map_tmul,
        Submodule.subtype_apply,cut_fixed,cut_other,TensorProduct.zero_tmul]
  rw [combine,LinearMap.coprod_apply,map_add,h₁,h₂,Prod.mk_add_mk,add_zero,zero_add]

variable (T : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber r)
    (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b))

include ht in
lemma right (hz : z * z = 1) (v : Fiber m ⊗[ℂ] Fiber n) :
    T (combine m n z (separate m n hz v)) = projector r z (T v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    simp only [combine,separate,LinearMap.coprod_apply,LinearMap.prod_apply,TensorProduct.map_tmul]
    change T ((projector m 1 x ⊗ₜ[ℂ] projector n z y) +
      (projector m (-1) x ⊗ₜ[ℂ] projector n (-z) y)) = _
    simp only [projector_apply,ht,one_smul,neg_one_smul,neg_smul,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
      TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.neg_tmul,TensorProduct.tmul_neg,
      map_smul,map_add,map_neg]
    module

def identify (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b))
    (hz : z * z = 1) : Pair m n z ≃ₗ[ℂ] parity r z :=
  LinearEquiv.ofBijective ((T.toLinearMap.comp (combine m n z)).codRestrict _ (by
    intro v
    apply sub_eq_zero.mpr
    change grading r (T (combine m n z v)) = z • T (combine m n z v)
    have hp := right T ht hz (combine m n z v)
    rw [left] at hp
    exact (congrArg (grading r) hp).trans
      ((grade_project hz _).trans (congrArg (z • ·) hp.symm)))) (by
    constructor
    · intro x y h
      have he : T (combine m n z x) = T (combine m n z y) := congrArg Subtype.val h
      exact (show Function.LeftInverse (separate m n hz) (combine m n z) from left hz).injective
        (T.injective he)
    · intro w
      refine ⟨separate m n hz (T.symm w.val),Subtype.ext ?_⟩
      exact (right T ht hz _).trans ((congrArg (projector r z) (T.apply_symm_apply w.val)).trans
        (project_fixed hz (sub_eq_zero.mp w.property))))


abbrev Even (m : ℕ) := parity m 1
abbrev Odd (m : ℕ) := parity m (-1)

def up (B : Op m) (h : ∀ w, grading m (B w) = -(B (grading m w))) :
    Even m →ₗ[ℂ] Odd m :=
  (B.toLinearMap.comp (Even m).subtype).codRestrict _ (by
    intro w
    have hw : grading m w.val = (1:ℂ) • w.val := sub_eq_zero.mp w.property
    apply sub_eq_zero.mpr
    change grading m (B w.val) = (-1:ℂ) • B w.val
    rw [h,hw,one_smul,neg_one_smul])

def down (B : Op m) (h : ∀ w, grading m (B w) = -(B (grading m w))) :
    Odd m →ₗ[ℂ] Even m :=
  (B.toLinearMap.comp (Odd m).subtype).codRestrict _ (by
    intro w
    have hw : grading m w.val = (-1:ℂ) • w.val := sub_eq_zero.mp w.property
    apply sub_eq_zero.mpr
    change grading m (B w.val) = (1:ℂ) • B w.val
    rw [h,hw,neg_one_smul,map_neg,neg_neg,one_smul])

def block (B : Op m) (C : Op n)
    (hb : ∀ w, grading m (B w) = -(B (grading m w)))
    (hc : ∀ w, grading n (C w) = -(C (grading n w))) :
    Block (Even m ⊗[ℂ] Even n) (Odd m ⊗[ℂ] Odd n)
      (Odd m ⊗[ℂ] Even n) (Even m ⊗[ℂ] Odd n) :=
  ⟨TensorProduct.map (up B hb) LinearMap.id,TensorProduct.map (down B hb) LinearMap.id,
   TensorProduct.map LinearMap.id (up C hc),TensorProduct.map LinearMap.id (down C hc)⟩

abbrev Target (m n : ℕ) :=
  (Odd m ⊗[ℂ] Even n) × (Even m ⊗[ℂ] Odd n)

def swap (m n : ℕ) : Target m n ≃ₗ[ℂ] Pair m n (-1) :=
  (LinearEquiv.prodComm ℂ _ _).trans ((LinearEquiv.refl ℂ _).prodCongr
    (TensorProduct.congr (LinearEquiv.refl ℂ _) (LinearEquiv.ofEq _ _ (by
      change parity n 1 = parity n (-(-1))
      rw [neg_neg]))))

def out (m n : ℕ) : Target m n →ₗ[ℂ] (Fiber m ⊗[ℂ] Fiber n) :=
  (combine m n (-1)).comp (swap m n).toLinearMap

lemma out_left (a : Odd m) (b : Even n) :
    out m n (a ⊗ₜ[ℂ] b,0) = a.val ⊗ₜ[ℂ] b.val := by
  simp only [out,swap,combine,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    LinearEquiv.prodComm_apply,LinearEquiv.prodCongr_apply,LinearEquiv.refl_apply,
    Prod.fst_swap,Prod.snd_swap,LinearMap.coprod_apply,map_zero,zero_add,
    TensorProduct.congr_tmul,TensorProduct.map_tmul]
  rfl

lemma out_right (a : Even m) (b : Odd n) :
    out m n (0,a ⊗ₜ[ℂ] b) = a.val ⊗ₜ[ℂ] b.val := by
  simp only [out,swap,combine,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    LinearEquiv.prodComm_apply,LinearEquiv.prodCongr_apply,LinearEquiv.refl_apply,
    Prod.fst_swap,Prod.snd_swap,LinearMap.coprod_apply,map_zero,add_zero,
    TensorProduct.map_tmul]
  rfl

lemma out_add (a : Odd m) (b : Even n) (u : Even m) (v : Odd n) :
    out m n (a ⊗ₜ[ℂ] b,u ⊗ₜ[ℂ] v) = a.val ⊗ₜ[ℂ] b.val + u.val ⊗ₜ[ℂ] v.val := by
  rw [← out_left,← out_right,← map_add,Prod.mk_add_mk,add_zero,zero_add]

lemma block_formula (B : Op m) (C : Op n) (P : Op r)
    (hb : ∀ w, grading m (B w) = -(B (grading m w)))
    (hc : ∀ w, grading n (C w) = -(C (grading n w)))
    (hp : ∀ a b, P (T (a ⊗ₜ[ℂ] b)) =
      T (B a ⊗ₜ[ℂ] b) + T (grading m a ⊗ₜ[ℂ] C b)) (v : Pair m n 1) :
    P (T (combine m n 1 v)) = T (out m n ((block B C hb hc).graded v)) := by
  rcases v with ⟨x,y⟩
  have l : P (T (combine m n 1 (x,0))) =
      T (out m n ((block B C hb hc).graded (x,0))) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [show (x+y,(0 : Odd m ⊗[ℂ] Odd n)) = (x,0) + (y,0) by simp]
      simp only [map_add,hx,hy]
    | tmul a b =>
      have ha : grading m a.val = (1:ℂ) • a.val := sub_eq_zero.mp a.property
      simp only [combine,block,Block.graded,LinearMap.coprod_apply,LinearMap.prod_apply,
        Function.prod,map_zero,add_zero,TensorProduct.map_tmul,Submodule.subtype_apply,
        LinearMap.id_apply,hp,ha,one_smul,out_add,map_add]
      rfl
  have h : P (T (combine m n 1 (0,y))) =
      T (out m n ((block B C hb hc).graded (0,y))) := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [show ((0 : Even m ⊗[ℂ] Even n),x+y) = (0,x) + (0,y) by simp]
      simp only [map_add,hx,hy]
    | tmul a b =>
      have ha : grading m a.val = (-1:ℂ) • a.val := sub_eq_zero.mp a.property
      simp only [combine,block,Block.graded,LinearMap.coprod_apply,LinearMap.prod_apply,
        Function.prod,map_zero,zero_add,TensorProduct.map_tmul,Submodule.subtype_apply,
        LinearMap.id_apply,hp,ha,neg_one_smul,TensorProduct.neg_tmul,LinearMap.neg_apply]
      rw [show (-(a ⊗ₜ[ℂ] down C hc b),down B hb a ⊗ₜ[ℂ] b) =
        -(a ⊗ₜ[ℂ] down C hc b,0) + (0,down B hb a ⊗ₜ[ℂ] b) by simp,
        map_add,map_neg,map_neg,out_left,out_right,map_add,map_neg,add_comm]
      rfl
  rw [show (x,y) = (x,0) + (0,y) by simp]
  simp only [map_add,l,h]


def src (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b)) :
    Pair m n 1 ≃ₗ[ℂ] Even r := identify T ht (by simp)

def dst (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b)) :
    Target m n ≃ₗ[ℂ] Odd r := (swap m n).trans (identify T ht (by simp))

include ht in
lemma chiral (B : Op m) (C : Op n) (P : Op r)
    (hb : ∀ w, grading m (B w) = -(B (grading m w)))
    (hc : ∀ w, grading n (C w) = -(C (grading n w)))
    (hP : ∀ w, grading r (P w) = -(P (grading r w)))
    (hp : ∀ a b, P (T (a ⊗ₜ[ℂ] b)) =
      T (B a ⊗ₜ[ℂ] b) + T (grading m a ⊗ₜ[ℂ] C b)) (v : Pair m n 1) :
    up P hP (src T ht v) = dst T ht ((block B C hb hc).graded v) :=
  Subtype.ext (block_formula T B C P hb hc hp v)

section LocalBlock
open D01_03
variable {U : Manifold} {K : CompactGroup} [MulAction K.G U]
  [ContMDiffSMul K.G.model U.model ∞ K.G U]
  {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e₁ : OrthonormalBasis (Fin m) ℝ V₁)
  (e₂ : OrthonormalBasis (Fin n) ℝ V₂)
  (e : OrthonormalBasis (Fin r) ℝ V)
  (j : K.G →* (V ≃ₗᵢ[ℝ] V))
  (hj : SmoothOrth (K := K) j)
  (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V)
  (A : (V₁ × V₂) ≃ₗ[ℝ] V)

def srcFrame (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b))
    (x : U) : Pair m n 1 ≃ₗ[ℂ] (plus e j U hj).bundle.fiber x :=
  (src T ht).trans (BottTrace.readFrame (space_frame e j U hj (z := 1) (by simp)) x).symm

def dstFrame (ht : ∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b))
    (x : U) : Target m n ≃ₗ[ℂ] (minus e j U hj).bundle.fiber x :=
  (dst T ht).trans (BottTrace.readFrame (space_frame e j U hj (z := -1) (by simp)) x).symm

include ht in
lemma frame_block (x : U) (l : ℝ) (ξ : Cotangent U x)
    (B : Op m) (C : Op n)
    (hb : ∀ w, grading m (B w) = -(B (grading m w)))
    (hc : ∀ w, grading n (C w) = -(C (grading n w)))
    (hp : ∀ a b, bott e (f x) (radial l (momentum f x ξ)) (T (a ⊗ₜ[ℂ] b)) =
      T (B a ⊗ₜ[ℂ] b) + T (grading m a ⊗ₜ[ℂ] C b)) (v : Pair m n 1) :
    symbol e j hj f l x ξ (srcFrame T e j hj ht x v) =
      dstFrame T e j hj ht x ((block B C hb hc).graded v) := by
  let D := BottTrace.readFrame (space_frame e j U hj (z := 1) (by simp)) x
  let F := BottTrace.readFrame (space_frame e j U hj (z := -1) (by simp)) x
  apply F.injective
  change F (symbol e j hj f l x ξ (D.symm (src T ht v))) =
    F (F.symm (dst T ht ((block B C hb hc).graded v)))
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  refine (read_symbol e j hj f l x ξ _).trans ?_
  change bott e _ _ (D (D.symm (src T ht v))).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact block_formula T B C _ hb hc hp v

theorem normalized_block
    {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
    (ha : ∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y)))
    (h : Comparison A) :
    ∃ (F : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber r)
      (hF : ∀ a b, grading r (F (a ⊗ₜ[ℂ] b)) = F (grading m a ⊗ₜ[ℂ] grading n b)),
      (∀ k a b, exterior e j k (F (a ⊗ₜ[ℂ] b)) =
        F (exterior e₁ j₁ k a ⊗ₜ[ℂ] exterior e₂ j₂ k b)) ∧
      ∀ (x : U) (y : V₁) (z : V₂), f x = A (y,z) →
      ∀ (l : ℝ) (ξ : V₁) (η : V₂) (v : Pair m n 1),
        let s := l / ‖A (ξ,η)‖
        let B := bott e₁ y (s • ξ)
        let C := bott e₂ z (s • η)
        symbol e j hj f l x (BottTrace.cot f x (A (ξ,η))) (srcFrame F e j hj hF x v) =
          dstFrame F e j hj hF x ((block B C (BottKoszul.oddSymbol e₁ y (s • ξ))
            (BottKoszul.oddSymbol e₂ z (s • η))).graded v) := by
  obtain ⟨F,hF,eqv,formula⟩ := tensor_action e₁ e₂ e A ha h
  refine ⟨F,hF,eqv,?_⟩
  intro x y z hx l ξ η v s B C
  apply frame_block F hF e j hj f x l _ B C
  intro a b
  rw [hx,momentum_cot]
  exact formula l y z ξ η a b

end LocalBlock
end Graded

namespace Models

theorem grid : ModelsSpec.grid := by
  intro d J c p Z hz ha hb hr
  exact gridSeam p (J := J) ⟨Z,hz,ha,hb⟩ hr

theorem charts : ModelsSpec.charts := by
  intro X Y V₁ V₂ _ _ _ _ _ _ f g
  exact local_chart f g

theorem product : ModelsSpec.product := by
  intro d J
  refine ⟨globalChart J,fun _ => rfl,fun _ => rfl,?_⟩
  intro X Y L e a b
  refine ⟨productInclusion J e a b,fun _ => rfl,?_,?_⟩
  · intro u v ha hb k x
    exact product_equivariant J e a b u v ha hb k x
  intro V₁ V₂ V _ _ _ _ _ _ _ _ _ f g A
  refine ⟨sumChart e f g A,fun _ => rfl,?_,?_⟩
  · intro K u v j₁ j₂ j hf hg ha k x
    exact sumChart_equivariant u v e f g A hf hg ha k x
  intro hA x ξ η
  exact split_sum e f g A hA J a b x ξ η

open Local BottGridExcision.Graded Vertical
open scoped TensorProduct
set_option maxHeartbeats 2400000 in
theorem model : ModelsSpec.model := by
  intro r V _ _ _ e K j hj U _ _ f hf
  refine ⟨_,_,_,_,seam e j f hj hf,(plus e j U hj).read,(minus e j U hj).read,
    exterior e j,Local.model e j hj f hf,rfl,space_frame e j U hj (by simp),
    space_frame e j U hj (by simp),exterior_covers e j,
    (plus e j U hj).read_move,(minus e j U hj).read_move,?_,?_⟩
  · intro x l η v
    have h := read_symbol e j hj f l x (BottTrace.cot f x η) v
    rw [momentum_cot] at h
    exact h
  intro m n V₁ V₂ _ _ _ _ _ _ e₁ e₂ A j₁ j₂ ha h
  obtain ⟨T,ht,eqv,hb⟩ := normalized_block e₁ e₂ e j hj f A ha h
  refine ⟨exterior e₁ j₁,exterior e₂ j₂,T,srcFrame T e j hj ht,dstFrame T e j hj ht,
    exterior_covers e₁ j₁,exterior_covers e₂ j₂,ht,eqv,?_,?_,?_⟩
  · intro x v
    let D := BottTrace.readFrame (space_frame e j U hj (z := 1) (by simp)) x
    exact congrArg Subtype.val (D.apply_symm_apply (src T ht v))
  · intro x v
    let F := BottTrace.readFrame (space_frame e j U hj (z := -1) (by simp)) x
    exact congrArg Subtype.val (F.apply_symm_apply (dst T ht v))
  intro x y z hx l ξ η s B G
  exact ⟨BottKoszul.oddSymbol e₁ y (s • ξ),BottKoszul.oddSymbol e₂ z (s • η),
    hb x y z hx l ξ η⟩

end Models
end IndexGeometry.GEO12.Support.BottGridExcision
