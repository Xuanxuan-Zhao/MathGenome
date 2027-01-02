import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftSmoothKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff
open JointExpansions.AN19 MeasureTheory Set Filter Topology TopologicalSpace
namespace IndexGeometry.GEO12.LiftSmoothKernel
open Psi LiftApproximation

theorem partialCompact : partialCompactType := by
  intro pc M hM D T n R P ha hp d ν I O s X Y
  have h i := pc hM (R i) (ha i 0) (hp i) ν (s := s) (t := s-1) (by linarith) X Y
  refine ⟨h,?_⟩
  intro F G hf hg
  choose L hl hc using h
  choose U hu using hf
  choose V hv using hg
  let S := fun i => (U i).comp ((L i).comp (V i))
  refine ⟨∑ i, S i,?_,?_⟩
  · obtain ⟨g,_,eg⟩ := Quantize.smoothMap hM ν Y
    intro f x hx
    rw [eg,LinearMap.sum_apply,map_sum,sum_apply]
    exact Finset.sum_congr rfl fun i _ => (eg _ _).mp
      (hu i _ _ (hl i _ _ (hv i f x hx)))
  · exact (compactOperator (RingHom.id ℂ) X.V Y.V).sum_mem
      (f := S) (fun i _ => ((hc i).comp_clm (V i)).clm_comp (U i))

open BundleCalculus BundleCalculus.Extension CalculusRectangles
open private op incl moved base_move dom_of_base move_smooth wt_smooth jac jac_smooth_pair
  wt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

variable {n p q : ℕ} {A : SmoothAtlas n} (B : FrameBundle A q) (R : FrameBundle A p)
  {H : Idx A} (ρ : Test A H) (r : Fin p) (b : Fin q) (K : FullKernel n)

private def full (H : Idx A) : Test A H →L[ℂ] KernelTest (⊤ : Opens (E n)) :=
  TestFunction.monoCLM ℂ

private lemma full_val (φ : Test A H) (z) : full H φ z = φ z := by
  have h : box A H ≤ kernelDomain (⊤ : Opens (E n)) := fun _ _ => ⟨trivial,trivial⟩
  rw [full,TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h⟩]

private def globalKernel : BundleKernel B R :=
  assemble B R (fun _ : Unit => H) (fun _ => ρ)
    (fun _ c d => if c = r then if d = b then K.comp (full H) else 0 else 0)

private lemma global_val (i j : A.Index) (a l) (φ : Test A (i,j)) :
    (globalKernel B R ρ r b K).val i j a l φ =
      K (full H (transfer B R ρ (i,j) a l r b φ)) := by
  classical
  simp [globalKernel,assemble]
  rw [piece_apply]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true]
    rw [Finset.sum_eq_single b]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  · intro c _ hc; simp [hc]
  · simp

private lemma smoothDensity (I : Idx A) (a l) {f : Pair n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (pushDensity B R ρ I a l r b f) (box A I) := by
  intro x hx
  by_cases h : x ∈ dom A H I
  · have nh := (op _ _ _).mem_nhds h
    have hw := (wt_smooth B R I H a l r b).contDiffAt ((op _ _ _).mem_nhds (moved h))
    have hprod := hf.contDiffAt.mul (ρ.contDiff.contDiffAt.mul hw)
    have hs := ((jac_smooth_pair A H I).contDiffAt nh).smul
      (hprod.comp x ((move_smooth A H I).contDiffAt nh))
    exact (hs.congr_of_eventuallyEq (eventually_of_mem nh fun _ ht =>
      indicator_of_mem ht _)).contDiffWithinAt
  · let S := base A H '' tsupport ρ
    have hc : IsCompact S := ρ.hasCompactSupport.image_of_continuousOn
      ((unchartContinuous A H.1 H.2).mono ρ.tsupport_subset)
    have hn : base A I x ∉ S := by
      rintro ⟨z,hz,e⟩
      exact h (dom_of_base hx (ρ.tsupport_subset hz) e)
    have cn := (unchartContinuous A I.1 I.2).continuousAt ((box A I).isOpen.mem_nhds hx)
    apply ContDiffAt.contDiffWithinAt
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cn.eventually (hc.isClosed.isOpen_compl.eventually_mem hn)] with y hy
    by_cases t : y ∈ dom A H I
    · have hz : move A H I y ∉ tsupport ρ := fun he => hy ⟨_,he,base_move t⟩
      simp [pushDensity,t,image_eq_zero_of_notMem_tsupport hz]
    · exact indicator_of_notMem t _

private lemma global_smooth (hk : IsSmoothingKernel K) :
    SmoothKernel (globalKernel B R ρ r b K) := by
  obtain ⟨f,hf,he⟩ := hk
  have h : ContDiff ℝ ∞ f := contDiffOn_univ.mp (hf.mono fun _ _ => ⟨trivial,trivial⟩)
  have eq (i j : A.Index) (a l) (φ : Test A (i,j)) :
      (globalKernel B R ρ r b K).val i j a l φ =
      ∫ z, pushDensity B R ρ (i,j) a l r b f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
    rw [global_val,he,← density_pair]
    simp only [kernelPairing,full_val]
  exact ⟨fun i j a l => ⟨_,(smoothDensity B R ρ r b (i,j) a l h).mono
    (fun _ hz => hz.1),fun φ _ => eq i j a l φ⟩,
    fun i a l => ⟨_,smoothDensity B R ρ r b (i,i) a l h,eq i i a l⟩⟩

open BundleProductKernel.Extension (OutTest outTest)
open BundleProductKernel.Local (localized_test change_pair)
private def whole {U : Opens (E n)} (u : TestSpace U) : TestSpace (n := n) ⊤ :=
  ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩

private lemma transferSum {o t i j : A.Index} (α : TestSpace (patch A o))
    (η : TestSpace (patch A t)) (a : Fin p) (v v' : TestSpace (patch A i))
    (hv : ∀ x, v' x = v x * liftCut A o α ((A.chart i).symm x))
    (w : BundleCalculus.Tests A o p) (hw : OutTest R i o a v' w)
    (u : BundleCalculus.Tests A j q) (y : TestSpace (patch A t))
    (hy : ∀ x, y x = η x * components B t j u x b) :
    (∑ l, (globalKernel B R (H := (o,t)) (productTest α η) r b K).val i j a l
      (productTest v (u l))) = kernelAction K (whole y) (whole (w r)) := by
  simp only [global_val,← map_sum,kernelAction]
  congr 1
  apply TestFunction.ext
  rintro ⟨x,z⟩
  rw [full_val]
  let ev := FunLike.coeAddMonoidHom (Test A (o,t)) (Pair n) ℂ
  change ev (∑ l, transfer B R (H := (o,t)) (productTest α η) (i,j) a l r b
    (productTest v (u l))) (x,z) = w r x * y z
  simp only [map_sum,Finset.sum_apply,ev,FunLike.coeAddMonoidHom_apply,transfer_explicit]
  rw [hw r,hy,components]
  by_cases hx : x ∈ overlap A i o
  · rw [indicator_of_mem hx,hv]
    have e : (A.chart i).symm (transition A i o x) = (A.chart o).symm x :=
      (A.chart i).left_inv hx.2
    rw [e,liftCut,indicator_of_mem ((A.chart o).map_target hx.1),(A.chart o).right_inv hx.1]
    by_cases hz : z ∈ overlap A j t
    · have h : (x,z) ∈ dom A (i,j) (o,t) := ⟨hx,hz⟩
      simp only [indicator_of_mem h,indicator_of_mem hz,Matrix.mulVec,dotProduct,Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change α x * η z * (R.S i o x a r * B.S t j (transition A j t z) b l *
        (absJacobian (transition A i o) x : ℂ) *
        (v (transition A i o x) * u l (transition A j t z))) = _
      ring
    · have h : (x,z) ∉ dom A (i,j) (o,t) := fun h => hz h.2
      simp [indicator_of_notMem h,indicator_of_notMem hz]
  · have h : (x,z) ∉ dom A (i,j) (o,t) := fun h => hx h.1
    simp [indicator_of_notMem h,indicator_of_notMem hx]

open LocalCalculus (backPoint back_mem back_chart)
variable {M : Manifold} {D T : SmoothBundle M ℂ} (C : Presentation D T)
  {o t : C.atlas.Index} (α : TestSpace (patch C.atlas o)) (η : TestSpace (patch C.atlas t))
  (r' : Fin T.rank) (b' : Fin D.rank)

private lemma pairOutput (s : T.sections) (f : E M.dim → ℂ)
    (hs : ∀ x, C.base x ∉ (C.atlas.chart o).source → s.val x = 0)
    (he : ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas o,
      chartComponent C T o s l z = if l = r' then α z * f z else 0)
    (i : C.atlas.Index) (a : Fin T.rank) (v v' : TestSpace (patch C.atlas i))
    (hsub : tsupport v' ⊆ overlap C.atlas o i)
    (hv : ∀ x, v' x = v x * liftCut C.atlas o α ((C.atlas.chart i).symm x))
    (w : BundleCalculus.Tests C.atlas o T.rank) (hw : OutTest C.dst i o a v' w) :
    testPairing f (w r') = testPairing (chartComponent C T i s a) v := by
  rw [change_pair hsub hw]
  apply integral_congr_ae
  filter_upwards with z
  rw [hv]
  by_cases hz : z ∈ patch C.atlas i
  · let x := backPoint C i z
    have ex : C.base x = (C.atlas.chart i).symm z := C.base.apply_symm_apply _
    rw [← ex,liftCut]
    change _ = T.coord (C.center i) x (s.val x) a * v z
    by_cases hx : C.base x ∈ (C.atlas.chart o).source
    · rw [indicator_of_mem hx,← C.dst_change i o x (back_mem C i hz) hx]
      have hc (l : Fin T.rank) : T.coord (C.center o) x (s.val x) l =
          if l = r' then α (C.atlas.chart o (C.base x)) * f (C.atlas.chart o (C.base x)) else 0 := by
        have e := he l _ ((C.atlas.chart o).map_source hx)
        exact (congrArg (fun y => T.coord (C.center o) y (s.val y) l)
          (back_chart C o hx).symm).trans e
      have et : transition C.atlas o i z = C.atlas.chart o (C.base x) := congrArg _ ex.symm
      rw [et,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
      simp only [hc,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      ring
    · rw [indicator_of_notMem hx,hs x hx,map_zero]
      simp
  · have hn : z ∉ tsupport v := fun h => hz (v.tsupport_subset h)
    simp [image_eq_zero_of_notMem_tsupport hn]

private lemma conclude {P : Action D T} {L : BundleKernel C.src C.dst}
    (ha : Acts C L P) (hs : SmoothKernel L) : Conclusion C P := by
  have hc : ClassicalKernel 1 L :=
    ⟨hs.1,fun i u v => (Bolker.smooth_classical (hs.2 i u v) 1).1⟩
  obtain ⟨a,hlead⟩ := BundleCalculus.principal_conditional hc
  refine ⟨⟨L,ha,hs⟩,⟨C,L,ha,hs⟩,C,L,a,ha,hc,hlead,?_⟩
  intro i x hx ξ hξ v
  have hz : (WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l)) : E M.dim) ≠ 0 := by
    intro h
    apply hξ
    apply (chartBasis (C.center i) x).ext
    intro l
    exact congrArg (fun z : E M.dim => z l) h
  have ht := (C.atlas.chart i).map_source hx
  have he : a i (C.atlas.chart i (C.base x),WithLp.toLp 2
      (fun l => ξ (chartBasis (C.center i) x l))) = 0 := by
    ext u w
    exact ((hlead.2 i _ ht _ hz u w 0).mp
      ((Bolker.smooth_classical (hs.2 i u w) 1).2 (_,_) ht)).symm
  rw [he]
  simp

private lemma fromFormula {d : Sym M.dim} (hd : JointExpansions.AN19.Smoothing univ d)
    {P : Action D T}
    (hp : ∀ s : D.sections,
      (∀ x, C.base x ∉ (C.atlas.chart o).source → (P s).val x = 0) ∧
      ∃ y : TestSpace (patch C.atlas t),
        (∀ z, y z = η z * chartComponent C D t s b' z) ∧
        ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas o,
          chartComponent C T o (P s) l z = if l = r' then α z * Op d y z else 0) :
    Conclusion C P := by
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude (U := ⊤) (hd 0))
  have hl : IsSmoothingKernel L := by
    apply ProperCalculus.smoothing.mp
    intro m
    have h := KernelLimit.leftAmplitude (U := ⊤) (hd m)
    obtain ⟨g,hg,e,_⟩ := KernelLimit.regular h hL
    exact ⟨⟨g,hg,e⟩,fun x hx => ⟨⊤,hx,L,⟨le_rfl,fun _ => rfl⟩,_,h,hL⟩⟩
  refine conclude C ?_ (global_smooth C.src C.dst (H := (o,t)) (productTest α η) r' b' L hl)
  intro i j s hs u hu v
  obtain ⟨hz,y,hy,he⟩ := hp s
  have ey (x) : y x = η x * components C.src t j u x b' := by
    rw [hy]
    by_cases h : x ∈ patch C.atlas t
    · rw [LocalCalculus.components_eq C j s hs u hu t h]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport η from
        fun hx => h (η.tsupport_subset hx)),zero_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨v',hv,ev⟩ := localized_test i o α (v a)
  obtain ⟨w,hw⟩ := outTest C.dst i o a v' hv
  exact (transferSum C.src C.dst r' b' L α η a (v a) v' ev w hw u y ey).trans
    ((KernelLimit.agreement (hd 0) hL (whole y) (whole (w r'))).trans
      (pairOutput C α r' (P s) (Op d y) hz he i a (v a) v' hv ev w hw))

private lemma liftSupportSubset (i : A.Index) (χ : TestSpace (patch A i)) :
    tsupport (liftCut A i χ) ⊆ (A.chart i).source := by
  have hc := χ.hasCompactSupport.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono χ.tsupport_subset)
  refine (closure_minimal (fun _ h => lifted_mem i χ h) hc.isClosed).trans ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (A.chart i).map_target (χ.tsupport_subset hx)

open LocalCalculus (multiplier scalarWindow)
private lemma factorComponent (E' : SmoothBundle M ℂ) {f : M → ℂ}
    (hf : ScalarOn M univ f) (i : C.atlas.Index) (s : E'.sections) (a : Fin E'.rank) (z) :
    chartComponent C E' i (multiplier E' hf s) a z =
      f (backPoint C i z) * chartComponent C E' i s a z := by
  change E'.coord (C.center i) (backPoint C i z)
    (f (backPoint C i z) • s.val (backPoint C i z)) a = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem rectangleSmoothing : rectangleSmoothingType := by
  intro M hM D T d hd C W k j η b r P hp
  have hz (s : D.sections) (x) (h : C.base x ∉ (C.atlas.chart (W.idx k)).source) :
      (P s).val x = 0 :=
    (hp s).1 x (fun hx => h (liftSupportSubset (W.idx k) (W.inCut k) hx))
  refine ⟨fromFormula C (W.outCut k) η r b hd (fun s => ⟨hz s,(hp s).2⟩),?_⟩
  intro f g hf hg
  let F := multiplier T hf
  let G := multiplier D hg
  let α := BundleProductKernel.localPiece (W.outCut k) _ ((scalarWindow C hM hf).smooth (W.idx k))
  let β := BundleProductKernel.localPiece η _ ((scalarWindow C hM hg).smooth j)
  refine ⟨F,G,fun _ _ => rfl,fun _ _ => rfl,fromFormula C α β r b hd ?_⟩
  intro s
  obtain ⟨y,hy,he⟩ := (hp (G s)).2
  refine ⟨?_,y,?_,?_⟩
  · intro x hx
    change f x • (P (G s)).val x = 0
    rw [hz _ _ hx,smul_zero]
  · intro z
    rw [hy,factorComponent C D hg]
    exact (mul_assoc (η z) (g (backPoint C j z)) _).symm
  · intro l z hz'
    change chartComponent C T (W.idx k) (F (P (G s))) l z = _
    rw [factorComponent C T hf,he l z hz']
    split
    · change _ = W.outCut k z * f (backPoint C (W.idx k) z) * Op d y z
      ring
    · exact mul_zero _

theorem retainedSmoothing : retainedSmoothingType := by
  intro ho M hM D T R ha ε he P hp
  have hd : JointExpansions.AN19.Smoothing univ (R.cut ε) :=
    fun m => ho R.axes.toAxes (ha m) ε he
  exact rectangleSmoothing hM hd hp

end IndexGeometry.GEO12.LiftSmoothKernel
