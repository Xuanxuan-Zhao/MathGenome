import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductSumApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol

noncomputable section
namespace IndexGeometry.GEO12.ProductHomotopy
open CompactProduct LiftBundleGeometry Psi Set
open scoped _root_.Manifold ContDiff Topology
open LiftLocalization.Results
open LiftBundleGeometry.Results (enter_leave enter_smooth leave_smooth localDiffeo region_open)
open ProductSumApproximation
set_option maxHeartbeats 450000
variable (d : LiftBundleGeometry.BundleData)

-- Push the chart basis through the base projection, append zero vertical velocity,
-- and push back by the product chart.
private lemma localCont (i : Fin d.P.n) (a : d.M) (j : Fin d.M.dim) :
    ContinuousOn (fun m : d.M => (⟨m, mfderiv d.X.model d.M.model
      (fun z => d.Z.enter i (z,d.Z.read i m)) (d.Z.base m)
      (mfderiv d.M.model d.X.model d.Z.base m (chartBasis a m j))⟩ :
      TangentBundle d.M.model d.M)) (chartDomain a ∩ d.Z.region i) := by
  let U := chartDomain a ∩ d.Z.region i
  have hb := (ContMDiff.continuous_tangentMap d.Z.baseSmooth (by simp)).comp_continuousOn
    ((basisSection_cont a j).mono (show U ⊆ _ from inter_subset_left))
  have hy := (Bundle.Trivialization.continuous_zeroSection ℝ (F := Model d.F)
    (E := TangentSpace d.F.model)).comp_continuousOn
      ((leave_smooth d.Z i).continuousOn.snd.mono (show U ⊆ _ from inter_subset_right))
  have hp := (contMDiff_equivTangentBundleProd_symm (n := 0) (I := d.X.model)
    (I' := d.F.model) (M := d.X) (M' := d.F)).continuous.comp_continuousOn (hb.prodMk hy)
  refine ContinuousOn.congr (f := fun m => tangentMap (d.X.model.prod d.F.model)
    d.M.model (d.Z.enter i) ((equivTangentBundleProd d.X.model d.X d.F.model d.F).symm
    (tangentMap d.M.model d.X.model d.Z.base (basisSection a j m),
      ⟨d.Z.read i m,0⟩))) ?_ ?_
  · intro m hm
    exact (((enter_smooth d.Z i).contMDiffAt
      (((d.P.opened i).prod isOpen_univ).mem_nhds
        (show (d.Z.base m,d.Z.read i m) ∈ _ from ⟨hm.2,trivial⟩))).continuousAt_tangentMap
          (by simp)).comp_continuousWithinAt (hp m hm)
  intro m hm
  let x := d.Z.base m
  let y := d.Z.read i m
  let v := mfderiv d.M.model d.X.model d.Z.base m (chartBasis a m j)
  have eq : mfderiv (d.X.model.prod d.F.model) d.M.model (d.Z.enter i) (x,y)
      (v,(0 : Tangent d.F y)) =
      mfderiv d.X.model d.M.model (fun z => d.Z.enter i (z,y)) x v := by
    have h := (localDiffeo d.Z i (x,y) ⟨hm.2,trivial⟩).mdifferentiableAt (by simp)
    refine (mfderiv_prod_eq_add_apply (v := ((show Model d.X from v), (0 : Model d.F))) h).trans ?_
    exact (congrArg (_ + ·) (map_zero (mfderiv d.F.model d.M.model (fun z => d.Z.enter i (x,z)) y))).trans (add_zero _)
  refine Eq.trans ?_ (congrArg (fun w => (⟨d.Z.enter i (x,y),w⟩ : TangentBundle d.M.model d.M)) eq.symm)
  exact congrArg (fun z => (⟨z, (show Model d.M from mfderiv d.X.model d.M.model
    (fun z => d.Z.enter i (z,y)) x v)⟩ : TangentBundle d.M.model d.M))
    (enter_leave d.Z i m hm.2).symm

set_option backward.isDefEq.respectTransparency false in
private lemma componentCont (a : d.M) (j : Fin d.M.dim) (i : Fin d.P.n) :
    ContinuousOn (fun p : LiftLocalization.Samples d.D.total =>
      (d.P.φ i (d.Z.base p.1))^2 * HorizontalCov d.Z i (d.Z.base p.1) (d.Z.read i p.1)
        (dualCoord a p.1 p.2.1) (mfderiv d.M.model d.X.model d.Z.base p.1 (chartBasis a p.1 j)))
      (operatorPatch d.D.total d.H.total a ×ˢ univ) := by
  let U : Set (LiftLocalization.Samples d.D.total) :=
    (chartDomain a ∩ d.Z.region i) ×ˢ univ
  let t := trivializationAt (Model d.M) (TangentSpace d.M.model) a
  let v : ∀ m : d.M, Tangent d.M m := fun m => mfderiv d.X.model d.M.model
    (fun z => d.Z.enter i (z,d.Z.read i m)) (d.Z.base m)
    (mfderiv d.M.model d.X.model d.Z.base m (chartBasis a m j))
  have ht : ContinuousOn (fun p : LiftLocalization.Samples d.D.total =>
      tangentCoords a ⟨p.1,v p.1⟩) U := by
    refine (t.continuousOn.comp ((localCont d i a j).comp continuousOn_fst
      (fun _ h => h.1)) ?_).snd
    intro p hp
    apply t.mem_source.mpr
    unfold t
    rw [TangentBundle.trivializationAt_baseSet]
    change p.1 ∈ (chartAt _ a).source
    simpa only [chartDomain,extChartAt_source] using hp.1.1
  have hξ : ContinuousOn (fun p : LiftLocalization.Samples d.D.total =>
      dualCoord a p.1 p.2.1 (v p.1)) U := by
    refine ContinuousOn.congr (f := fun p : LiftLocalization.Samples d.D.total => ∑ k : Fin d.M.dim, tangentCoords a ⟨p.1,v p.1⟩ k *
      p.2.1 k) ?_ (fun p hp => dualCoord_apply a p.1 hp.1.1 (v p.1) p.2.1)
    exact continuousOn_finsetSum _ fun k _ => ((continuous_apply k).comp_continuousOn ht).mul
      ((continuous_apply k).comp_continuousOn continuousOn_snd.fst)
  have hb := (ContMDiff.continuous d.Z.baseSmooth).comp
    (continuous_fst (Y := (Fin d.M.dim → ℝ) × (Fin d.D.total.rank → ℂ)))
  intro p hp
  by_cases hi : p.1 ∈ d.Z.region i
  · have hφ := (continuousOn_univ.mp (d.P.scalar i).continuousOn).comp hb
    have hu : IsOpen U := ((isOpen_extChartAt_source _).inter (region_open d.Z i)).prod isOpen_univ
    exact (((hφ.pow 2).continuousOn.mul hξ).continuousAt
      (hu.mem_nhds ⟨⟨hp.1.1.1,hi⟩,trivial⟩)).continuousWithinAt
  · have he := (notMem_tsupport_iff_eventuallyEq.mp (mt (@d.P.supp i _) hi)).comp_tendsto
      (hb.continuousAt (x := p))
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [he] with q hq
    change d.P.φ i (d.Z.base q.1) = 0 at hq
    simp [hq]

private lemma fixedCont {h : Symbol d.D.total d.H.total} (hh : ContinuousSymbol h) :
    ContinuousSymbol (fixedHorizontal d h) := by
  intro a k
  let z := fun p : LiftLocalization.Samples d.D.total =>
    basePull d p.1 (horizontalProjection d p.1 (dualCoord a p.1 p.2.1))
  have hc : ContinuousOn (fun p => fun j => z p (chartBasis a p.1 j))
      (operatorPatch d.D.total d.H.total a ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro j
    refine (continuousOn_finsetSum Finset.univ (fun i _ => componentCont d a j i)).congr ?_
    intro p _
    change horizontalProjection d p.1 (dualCoord a p.1 p.2.1) _ = _
    simp only [horizontalProjection,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  refine ((hh a k).comp (continuousOn_fst.prodMk (hc.prodMk continuousOn_snd.snd))
    (fun _ hp => ⟨hp.1,trivial⟩)).congr ?_
  intro p _
  have he : dualCoord a p.1 (fun j => z p (chartBasis a p.1 j)) = z p := by
    apply (chartBasis a p.1).ext
    intro j
    simp [dualCoord]
  simp only [Function.comp_apply,he]
  rfl

private lemma joinCalc {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (J : (U × V) ≃ₗ[ℂ] W)
    (a a' c : U) (b e e' : V) (s t : ℂ) :
    J (s • a + t • a' + -c,b + (s • e + t • e')) =
    (s • J (a,0) + t • J (a',0) - J (c,0)) +
      (J (0,b) + (s • J (0,e) + t • J (0,e'))) := by
  simp only [← map_smul,← map_add,← map_sub]
  simp [sub_eq_add_neg]

private lemma pathCont {d : LiftBundleGeometry.BundleData} {c : Corners d} (p : Grid c)
    {S : SumBundle d.D.total c.fourth.total} {T : SumBundle d.H.total d.W.total}
    (h : SmoothSum S) (k : SmoothSum T) (a : d.M) (j : Fin T.bundle.rank) :
    ContinuousOn (fun z : ℝ × d.M × (Fin d.M.dim → ℝ) × (Fin S.bundle.rank → ℂ) =>
      T.bundle.coord a z.2.1 (p.path S T z.1 z.2.1 (dualCoord a z.2.1 z.2.2.1)
        ((S.bundle.coord a z.2.1).symm z.2.2.2)) j)
      (Icc 0 1 ×ˢ operatorPatch S.bundle T.bundle a ×ˢ univ) := by
  obtain ⟨Q,b,ha,_⟩ := p.pp.limits.1
  obtain ⟨R,f,hb,_⟩ := p.pp.limits.2
  obtain ⟨L,g,hc,_⟩ := p.mm.limits.2
  obtain ⟨N,u,hd,_⟩ := p.mm.limits.1
  let U : Set (ℝ × LiftLocalization.Samples S.bundle) :=
    Icc 0 1 ×ˢ operatorPatch S.bundle T.bundle a ×ˢ univ
  have get {σ : Symbol S.bundle T.bundle} (hs : ContinuousSymbol σ) :=
    (hs a j).comp (continuousOn_snd (s := U)) (fun _ hz => hz.2)
  have ht : ContinuousOn (fun z => ((z.1 : ℝ) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
  have hs : ContinuousOn (fun z => ((1-z.1 : ℝ) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_fst)
  refine ((((hs.mul (get (through_cont h.first k.left ha))).add
    (ht.mul (get (through_cont h.first k.left (fixedCont d ha))))).sub
      (get (through_cont h.second k.left hc))).add
    ((get (through_cont h.first k.right hb)).add
      ((hs.mul (get (through_cont h.second k.right hd))).add
        (ht.mul (get (through_cont h.second k.right (fixedCont c.mm hd))))))).congr ?_
  intro z _
  simp only [Grid.path,Block.graded,Function.prod,LinearMap.comp_apply,LinearMap.prod_apply,
    LinearMap.coprod_apply,LinearMap.neg_apply,Block.interpolate,LinearMap.add_apply,
    LinearMap.smul_apply,LinearEquiv.coe_coe,joinCalc,map_add,map_sub,map_smul,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rfl

open LinearMap Module
set_option maxHeartbeats 900000

private def entry (x : d.X) (f : d.E.fiber x →ₗ[ℂ] d.E'.fiber x)
    (k : Fin d.E'.rank) (j : Fin d.E.rank) :=
  d.E'.coord x x (f ((d.E.coord x x).symm (Pi.single j 1))) k

private lemma expand (x : d.X) (f : d.E.fiber x →ₗ[ℂ] d.E'.fiber x)
    (k : Fin d.E'.rank) (v : d.E.fiber x) :
    d.E'.coord x x (f v) k = ∑ j, entry d x f k j * d.E.coord x x v j := by
  conv_lhs =>
    rw [← (d.E.coord x x).symm_apply_apply v, pi_eq_sum_univ' (d.E.coord x x v)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma asRows (q : d.P.Q) (y : d.F)
    (f : d.E.fiber (d.P.π q) →ₗ[ℂ] d.E'.fiber (d.P.π q))
    (u : d.D.total.fiber (d.Z.pair q y)) (v : d.H.total.fiber (d.Z.pair q y))
    (h : ∀ j, d.H.cols y q y v j = f (d.D.cols y q y u j)) (k : Fin d.E'.rank) :
    d.H.rows (d.P.π q) q y v k =
      ∑ j, entry d (d.P.π q) f k j • d.D.rows (d.P.π q) q y u j := by
  apply (d.V.coord y y).injective
  funext l
  rw [d.H.rectangle,h,expand]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d.D.rectangle]

private def localAlpha (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y))
    (i : Fin d.P.n) :=
  zeroAxis d.α (d.P.π q) (HorizontalCov d.Z i (d.P.π q)
    (d.r.act (d.P.gauge i q) y) ξ)

private def patchedAlpha (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) :=
  ∑ i, (d.P.φ i (d.P.π q) : ℂ)^2 • localAlpha d q y ξ i

-- Each summand acts on the base factor. Transport the row formula through
-- the gauge before reading it as a column formula at the common representative.
private lemma asColumns {h w} (hl : LiftBundleGeometry.LiftedSymbol d h w)
    (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y))
    (v : d.D.total.fiber (d.Z.pair q y)) (l : Fin d.V.rank) :
    d.H.cols y q y (h _ ξ v) l = patchedAlpha d q y ξ (d.D.cols y q y v l) := by
  classical
  obtain ⟨⟨u,rfl,hu⟩,_⟩ := hl
  let x := d.P.π q
  simp only [patchedAlpha,Finset.sum_apply,LinearMap.sum_apply,map_sum,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ d.P.U i
  · let s : ∀ m, d.D.total.fiber m := Function.update 0 (d.Z.pair q y) v
    let t : ∀ m, d.H.total.fiber m := fun m => u i m ξ (s m)
    let g := d.P.gauge i q
    let z := d.r.act g y
    let a := d.P.sec i x
    let c := (d.P.φ i x : ℂ)^2
    let f := localAlpha d q y ξ i
    have row (k : Fin d.E'.rank) : d.H.rows x q y (t _) k =
        c • ∑ j, entry d x f k j • d.D.rows x q y (s _) j := by
      have loc : d.H.rows x a z (t _) k =
          c • ∑ j, entry d x f k j • d.D.rows x a z (s _) j := by
        apply (d.V.coord z z).injective
        funext b
        erw [← col_coord d.H i x hx z z _ b x k]
        dsimp only [t]
        erw [(hu i).2 x hx z z b]
        simp only [map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,expand]
        exact congrArg (c * ·) (Finset.sum_congr rfl fun j _ => congrArg (entry d x f k j * ·)
          (col_coord d.D i x hx z z (s _) b x j))
      have eq : d.P.right a g = q := d.P.trivial i q hx
      have trans : d.H.rows x (d.P.right a g) y (t _) k =
          c • ∑ j, entry d x f k j • d.D.rows x (d.P.right a g) y (s _) j := by
        apply (d.L.map g y).injective
        rw [map_smul,map_sum,← d.H.covariance x a g y t k,loc]
        dsimp only [z]
        simp only [map_smul,d.D.covariance x a g y s]
      rwa [eq] at trans
    have es : s (d.Z.pair q y) = v := Function.update_self ..
    rw [← es]
    apply (d.E'.coord x x).injective
    funext k
    rw [← d.H.rectangle,row]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,expand,map_sum,Finset.sum_apply,d.D.rectangle]
    rfl
  · have ho : d.Z.pair q y ∉ d.Z.region i := by
      change d.Z.base _ ∉ d.P.U i
      rwa [d.Z.proj]
    have hz : d.P.φ i (d.P.π q) = 0 := image_eq_zero_of_notMem_tsupport (mt (@d.P.supp i x) hx)
    rw [(hu i).1 _ ho,hz]
    simp

private def alphaPath (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ) :=
  ((1-t : ℝ) : ℂ) • patchedAlpha d q y ξ +
    (t : ℂ) • patchedAlpha d q y (basePull d _ (horizontalProjection d _ ξ))

private def horizontal (p : Lift d) (m : d.M) (ξ : Cotangent d.M m) (t : ℝ) :=
  ((1-t : ℝ) : ℂ) • p.h m ξ + (t : ℂ) • fixedHorizontal d p.h m ξ

private lemma cols (p : Lift d) (q : d.P.Q) (y : d.F)
    (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ)
    (v : d.D.total.fiber (d.Z.pair q y)) (j : Fin d.V.rank) :
    d.H.cols y q y (horizontal d p _ ξ t v) j =
    alphaPath d q y ξ t (d.D.cols y q y v j) := by
  simp only [horizontal,alphaPath,fixedHorizontal,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,asColumns d p.symbols]

private lemma rows (p : Lift d) (q : d.P.Q) (y : d.F)
    (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ)
    (v : d.D.total.fiber (d.Z.pair q y)) (k : Fin d.E'.rank) :
    d.H.rows (d.P.π q) q y (horizontal d p _ ξ t v) k =
    ∑ j, entry d (d.P.π q) (alphaPath d q y ξ t) k j • d.D.rows (d.P.π q) q y v j :=
  asRows d q y _ v _ (cols d p q y ξ t v) k

section
variable {M : Manifold} {D T : SmoothBundle M ℂ} (h : D.Metric) (k : T.Metric) (x : M)

private def duality (f : D.fiber x →ₗ[ℂ] T.fiber x) (g : T.fiber x →ₗ[ℂ] D.fiber x) :=
  ∀ v w, k.h x (f v) w = h.h x v (g w)

private lemma dualAdd {f f' g g'} (a : duality h k x f g) (b : duality h k x f' g') :
    duality h k x (f+f') (g+g') := by
  intro v w
  rw [LinearMap.add_apply,LinearMap.add_apply,k.add,a,b,h.hermitian x (g w + g' w),h.add,star_add,
    ← h.hermitian,← h.hermitian]

private lemma dualReal (s : ℝ) {f g} (a : duality h k x f g) :
    duality h k x ((s:ℂ) • f) ((s:ℂ) • g) := by
  intro v w
  rw [LinearMap.smul_apply,LinearMap.smul_apply,k.linear,a,h.hermitian x ((s:ℂ) • g w),h.linear,star_mul,
    ← h.hermitian]
  simp [mul_comm]

private lemma dualZero : duality h k x 0 0 := by
  intro v w
  have e : k.h x 0 w = 0 := by simpa using k.linear x 0 0 w
  have r : h.h x 0 v = 0 := by simpa using h.linear x 0 0 v
  simp [e,h.hermitian x 0 v,r]

private lemma dualSum {ι : Type} [Fintype ι]
    (f : ι → D.fiber x →ₗ[ℂ] T.fiber x) (g : ι → T.fiber x →ₗ[ℂ] D.fiber x)
    (a : ∀ i, duality h k x (f i) (g i)) : duality h k x (∑ i, f i) (∑ i, g i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using dualZero h k x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact dualAdd h k x (a i) ih

private lemma squareRe {f g} (a : duality h k x f g) (v : D.fiber x)
    (μ : ℂ) (he : g (f v) = μ • v) :
    (k.h x (f v) (f v)).re = μ.re * (h.h x v v).re := by
  have him : (h.h x v v).im = 0 := by
    have e := congrArg Complex.im (h.hermitian x v v)
    simp at e
    linarith
  rw [a,he,h.hermitian x (μ • v),h.linear]
  simp [Complex.mul_re,him]
end

variable {d} (c : Corners d)
private lemma patchDual (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) :
    duality c.a.h c.a.k (d.P.π q) (patchedAlpha d q y ξ) (patchedAlpha c.mp q y ξ) := by
  apply dualSum
  intro i
  change duality _ _ _ ((_ : ℂ)^2 • _) ((d.P.φ i (d.P.π q) : ℂ)^2 • _)
  rw [← Complex.ofReal_pow]
  apply dualReal
  have aux (l : Cotangent d.X (d.P.π q)) : duality c.a.h c.a.k (d.P.π q)
      (zeroAxis d.α _ l) (zeroAxis c.a.sym _ l) := by
    unfold zeroAxis
    split
    · exact dualZero _ _ _
    · exact c.a.dual _ _ (by assumption)
  exact aux (HorizontalCov d.Z i (d.P.π q) (d.r.act (d.P.gauge i q) y) ξ)

private lemma pathDual (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ) :
    duality c.a.h c.a.k (d.P.π q) (alphaPath d q y ξ t) (alphaPath c.mp q y ξ t) :=
  dualAdd _ _ _ (dualReal _ _ _ _ (patchDual c q y ξ))
    (dualReal _ _ _ _ (patchDual c q y _))

section
variable {E F H K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

-- The kernel of the sum is invariant under the first square. A nonzero
-- kernel would contain an eigenvector with opposite eigenvalues for the two squares.
private lemma squareKernel [FiniteDimensional ℂ E] (L R : Module.End ℂ E)
    (comm : ∀ x, L (R x) = R (L x))
    (hl : ∀ x, x ≠ 0 → ∀ μ : ℂ, L x = μ • x → 0 ≤ μ.re)
    (hr : ∀ x, x ≠ 0 → ∀ μ : ℂ, R x = μ • x → 0 < μ.re)
    (x : E) (hx : L x + R x = 0) : x = 0 := by
  let U := ker (L+R)
  have hU : ∀ z ∈ U, L z ∈ U := by
    intro z hz
    change L (L z) + R (L z) = 0
    rw [← comm,← map_add]
    exact (congrArg L (show L z + R z = 0 from hz)).trans (map_zero _)
  by_contra hn
  have : Nontrivial U := ⟨⟨⟨x,hx⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (L.restrict hU)
  obtain ⟨y,hy⟩ := hμ.exists_hasEigenvector
  have e : L y.val = μ • y.val := congrArg Subtype.val hy.apply_eq_smul
  have ny : y.val ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have ey : L y.val + R y.val = 0 := y.property
  have er : R y.val = (-μ) • y.val := by rw [neg_smul,← e]; exact eq_neg_of_add_eq_zero_right ey
  have h := hr _ ny _ er
  rw [Complex.neg_re] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (hl _ ny _ e))) h

private lemma verticalBlock [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (A : E →ₗ[ℂ] H) (D : F →ₗ[ℂ] K) (B : E →ₗ[ℂ] K) (C : F →ₗ[ℂ] H)
    (P : H →ₗ[ℂ] E) (Q : K →ₗ[ℂ] E)
    (hb : Function.Bijective B) (hc : Function.Bijective C)
    (cross : ∀ y, P (C y) = Q (D y))
    (comm : ∀ x, P (A (Q (B x))) = Q (B (P (A x))))
    (hl : ∀ x, x ≠ 0 → ∀ μ : ℂ, P (A x) = μ • x → 0 ≤ μ.re)
    (hr : ∀ x, x ≠ 0 → ∀ μ : ℂ, Q (B x) = μ • x → 0 < μ.re) :
    Function.Bijective (Block.graded ⟨A,D,B,C⟩) := by
  have dim : finrank ℂ (E × F) = finrank ℂ (H × K) := by
    rw [finrank_prod,finrank_prod,(LinearEquiv.ofBijective B hb).finrank_eq,
      (LinearEquiv.ofBijective C hc).finrank_eq,add_comm]
  suffices hi : Function.Injective (Block.graded ⟨A,D,B,C⟩) from
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  have e : A x = C y := sub_eq_zero.mp (by
    rw [sub_eq_add_neg]; exact congrArg Prod.fst h)
  have f : B x + D y = 0 := congrArg Prod.snd h
  have ex := squareKernel (P.comp A) (Q.comp B) comm hl hr x (by
    change P (A x) + Q (B x) = 0
    rw [e,cross,← map_add,add_comm,f,map_zero])
  subst x
  exact Prod.ext rfl (hc.1 (e.symm.trans ((map_zero A).trans (map_zero C).symm)))

-- If the zero vertical map is bijective, its domain is trivial. The
-- reverse horizontal corner then detects triviality of the target as well.
private lemma axisMap (A : E →ₗ[ℂ] H) (P : H →ₗ[ℂ] E)
    (a : Function.Bijective (0 : E →ₗ[ℂ] K) ∨ Function.Bijective A)
    (b : Function.Bijective (0 : H →ₗ[ℂ] F) ∨ Function.Bijective P) :
    Function.Bijective A := by
  rcases a with ha|ha
  · have he (x : E) : x = 0 := ha.1 rfl
    refine ⟨fun x y _ => (he x).trans (he y).symm,fun y => ⟨0,?_⟩⟩
    rw [map_zero]
    rcases b with hb|hb
    · exact hb.1 rfl
    · exact hb.1 ((he _).trans (he _).symm)
  exact ha
end

private lemma nonzeroComponent {E F ι : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (e : E ≃ₗ[ℂ] (ι → F)) {x : E} (hx : x ≠ 0) :
    ∃ j, e x j ≠ 0 := by
  by_contra! h
  exact hx (e.injective ((funext h).trans (map_zero e).symm))

variable {c} (p : Grid c) (q : d.P.Q) (y : d.F)
    (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ)

private lemma horPos (x : d.D.total.fiber (d.Z.pair q y)) (hx : x ≠ 0)
    (μ : ℂ) (he : horizontal c.mp p.mp _ ξ t (horizontal d p.pp _ ξ t x) = μ • x) :
    0 ≤ μ.re := by
  obtain ⟨j,hj⟩ := nonzeroComponent (d.D.cols y q y) hx
  have e := congrArg (fun v => d.D.cols y q y v j) he
  change c.mp.H.cols y q y _ j = _ at e
  erw [cols c.mp,cols d,map_smul,Pi.smul_apply] at e
  have h := squareRe _ _ _ (pathDual c q y ξ t) _ μ e
  have hn := CalkinSymbol.energyNN c.a.k (d.P.π q)
    (alphaPath d q y ξ t (d.D.cols y q y x j))
  rw [h] at hn
  exact nonneg_of_mul_nonneg_left hn (c.a.h.positive _ _ hj)

private lemma verPos (hη : VerticalCov d.Z q y ξ ≠ 0)
    (x : d.D.total.fiber (d.Z.pair q y)) (hx : x ≠ 0)
    (μ : ℂ) (he : p.pm.w _ ξ (p.pp.w _ ξ x) = μ • x) :
    0 < μ.re := by
  obtain ⟨j,hj⟩ := nonzeroComponent (d.D.rows (d.P.π q) q y) hx
  let η := VerticalCov d.Z q y ξ
  let v := d.D.rows (d.P.π q) q y x j
  have e : c.b.sym y η (d.β y η v) = μ • v := by
    have eq := congrArg (fun z => d.D.rows (d.P.π q) q y z j) he
    change c.pm.W.rows (d.P.π q) q y _ j = _ at eq
    erw [p.pm.symbols.2,p.pp.symbols.2,map_smul,Pi.smul_apply] at eq
    change zeroAxis c.b.sym y η (zeroAxis d.β y η v) = μ • v at eq
    simpa only [zeroAxis,show η ≠ 0 from hη,ite_false] using eq
  have hn : 0 < (c.b.k.h y (d.β y η v) (d.β y η v)).re :=
    c.b.k.positive _ _ (fun h => hj ((d.eb y η hη).1 (h.trans (map_zero _).symm)))
  rw [squareRe c.b.h c.b.k y (f := d.β y η) (g := c.b.sym y η) (c.b.dual y η hη) v μ e] at hn
  exact pos_of_mul_pos_left hn (CalkinSymbol.energyNN c.b.h y v)

private lemma cross (z : c.fourth.total.fiber (d.Z.pair q y)) :
    horizontal c.mp p.mp _ ξ t (p.mm.w _ ξ z) =
      p.pm.w _ ξ (horizontal c.mm p.mm _ ξ t z) := by
  apply (d.D.rows (d.P.π q) q y).injective
  funext k
  erw [rows c.mp,p.pm.symbols.2,rows c.mm,map_sum (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [p.mm.symbols.2,map_smul (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ))]
  rfl

private lemma commuting (x : d.D.total.fiber (d.Z.pair q y)) :
    horizontal c.mp p.mp _ ξ t (horizontal d p.pp _ ξ t (p.pm.w _ ξ (p.pp.w _ ξ x))) =
      p.pm.w _ ξ (p.pp.w _ ξ (horizontal c.mp p.mp _ ξ t (horizontal d p.pp _ ξ t x))) := by
  apply (d.D.rows (d.P.π q) q y).injective
  funext k
  erw [rows c.mp,p.pm.symbols.2,p.pp.symbols.2,rows c.mp,
    map_sum (zeroAxis d.β y (VerticalCov d.Z q y ξ)),
    map_sum (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [rows d,
    map_smul (zeroAxis d.β y (VerticalCov d.Z q y ξ)),
    map_smul (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ)),rows d,
    map_sum (zeroAxis d.β y (VerticalCov d.Z q y ξ)),
    map_sum (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ))]
  apply congrArg
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [p.pm.symbols.2,p.pp.symbols.2,
    map_smul (zeroAxis d.β y (VerticalCov d.Z q y ξ)),
    map_smul (zeroAxis c.b.sym y (VerticalCov d.Z q y ξ))]
  rfl

private lemma verBij {d : LiftBundleGeometry.BundleData} (r : Lift d)
    (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y))
    (h : VerticalCov d.Z q y ξ ≠ 0) : Function.Bijective (r.w _ ξ) := by
  have e (v : d.D.total.fiber (d.Z.pair q y)) (j : Fin d.E.rank) :
      d.W.rows (d.P.π q) q y (r.w _ ξ v) j =
        d.β y (VerticalCov d.Z q y ξ) (d.D.rows (d.P.π q) q y v j) := by
    rw [r.symbols.2]
    simp [zeroAxis,h]
  constructor
  · intro u v huv
    apply (d.D.rows (d.P.π q) q y).injective
    funext j
    apply (d.eb y _ h).1
    rw [← e,← e,huv]
  intro v
  choose f hf using fun j => (d.eb y _ h).2 (d.W.rows (d.P.π q) q y v j)
  refine ⟨(d.D.rows (d.P.π q) q y).symm f, (d.W.rows (d.P.π q) q y).injective ?_⟩
  funext j
  rw [e,LinearEquiv.apply_symm_apply,hf]

private lemma fd {M : Manifold} (D : SmoothBundle M ℂ) (x : M) :
    FiniteDimensional ℂ (D.fiber x) :=
  Module.Finite.of_surjective (D.coord x x).symm.toLinearMap (D.coord x x).symm.surjective

private lemma offAxis (hη : VerticalCov d.Z q y ξ ≠ 0) :
    Function.Bijective (((p.patched _ ξ).interpolate (p.fixed _ ξ) t).graded) := by
  let m := d.Z.pair q y
  exact @verticalBlock (d.D.total.fiber m) (c.fourth.total.fiber m)
    (d.H.total.fiber m) (d.W.total.fiber m) _ _ _ _ _ _ _ _
    (fd d.D.total m) (fd c.fourth.total m) (fd d.H.total m) (fd d.W.total m)
    (horizontal d p.pp m ξ t) (horizontal c.mm p.mm m ξ t)
    (p.pp.w m ξ) (p.mm.w m ξ) (horizontal c.mp p.mp m ξ t) (p.pm.w m ξ)
    (verBij p.pp q y ξ hη) (verBij p.mm q y ξ hη) (cross p q y ξ t)
    (commuting p q y ξ t) (horPos p q y ξ t) (verPos p q y ξ hη)

private def Axis : Prop :=
  ∀ (d : LiftBundleGeometry.BundleData) {h w}, LiftBundleGeometry.LiftedSymbol d h w →
    ∀ m ξ, ξ ≠ 0 → Function.Bijective (w m ξ) ∨
      (fixedHorizontal d h m ξ = h m ξ ∧ Function.Bijective (h m ξ))

private lemma axisInfo {d : LiftBundleGeometry.BundleData} (r : Lift d) (ax : Axis)
    (q : d.P.Q) (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) (t : ℝ)
    (hne : ξ ≠ 0) (hz : VerticalCov d.Z q y ξ = 0) :
    r.w (d.Z.pair q y) ξ = 0 ∧
    (Function.Bijective (0 : d.D.total.fiber (d.Z.pair q y) →ₗ[ℂ] d.W.total.fiber (d.Z.pair q y)) ∨
      Function.Bijective (horizontal d r (d.Z.pair q y) ξ t)) := by
  have e : r.w (d.Z.pair q y) ξ = 0 := by
    apply LinearMap.ext
    intro v
    apply (d.W.rows (d.P.π q) q y).injective
    funext k
    rw [r.symbols.2]
    simp [zeroAxis,hz]
  refine ⟨e,?_⟩
  rcases ax d r.symbols _ ξ hne with h|⟨h,hb⟩
  · exact Or.inl (e ▸ h)
  right
  unfold horizontal
  rw [h,← add_smul,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_smul]
  exact hb

private lemma diagonal {E F H K : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K] (A : E →ₗ[ℂ] H) (D : F →ₗ[ℂ] K)
    (B : E →ₗ[ℂ] K) (C : F →ₗ[ℂ] H) (b : B = 0) (e : C = 0)
    (ha : Function.Bijective A) (hd : Function.Bijective D) :
    Function.Bijective (Block.graded ⟨A,D,B,C⟩) := by
  subst B C
  let J := (LinearEquiv.ofBijective A ha).prodCongr (LinearEquiv.ofBijective D hd)
  have eq : Block.graded ⟨A,D,0,0⟩ = J.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change (A u + -(0 : F →ₗ[ℂ] H) v,(0 : E →ₗ[ℂ] K) u + D v) = (A u,D v)
    simp
  rw [eq]
  exact J.bijective

private lemma onAxis (ax : Axis) (hne : ξ ≠ 0) (hη : VerticalCov d.Z q y ξ = 0) :
    Function.Bijective (((p.patched _ ξ).interpolate (p.fixed _ ξ) t).graded) := by
  let m := d.Z.pair q y
  obtain ⟨b,a⟩ := axisInfo p.pp ax q y ξ t hne hη
  obtain ⟨e,f⟩ := axisInfo p.mm ax q y ξ t hne hη
  have u := (axisInfo p.mp ax q y ξ t hne hη).2
  have v := (axisInfo p.pm ax q y ξ t hne hη).2
  let A := horizontal d p.pp m ξ t
  let D : c.fourth.total.fiber m →ₗ[ℂ] d.W.total.fiber m := horizontal c.mm p.mm m ξ t
  exact diagonal A D (p.pp.w m ξ) (p.mm.w m ξ) b e
    (axisMap (K := d.W.total.fiber m) (F := c.fourth.total.fiber m) A
      (horizontal c.mp p.mp m ξ t) a u)
    (axisMap (K := d.H.total.fiber m) (F := d.D.total.fiber m) D
      (horizontal c.pm p.pm m ξ t) f v)

private lemma invertible (ax : Axis) (m : d.M) (ξ : Cotangent d.M m) (hne : ξ ≠ 0) :
    Function.Bijective (((p.patched m ξ).interpolate (p.fixed m ξ) t).graded) := by
  obtain ⟨q,y,rfl⟩ : ∃ q y, d.Z.pair q y = m := ⟨_,_,d.Z.onto m⟩
  by_cases hz : VerticalCov d.Z q y ξ = 0
  · exact onAxis p q y ξ t ax hne hz
  exact offAxis p q y ξ t hz

abbrev Results.PathProperties := @ProductHomotopy.PathProperties

theorem homotopy : Spec.homotopy := by
  intro _ ax _ d c _ p S T h k
  refine ⟨pathCont p h k,?_⟩
  intro t _ m ξ hne
  exact (T.fiber m).bijective.comp
    ((invertible p t ax m ξ hne).comp (S.fiber m).symm.bijective)

end IndexGeometry.GEO12.ProductHomotopy
