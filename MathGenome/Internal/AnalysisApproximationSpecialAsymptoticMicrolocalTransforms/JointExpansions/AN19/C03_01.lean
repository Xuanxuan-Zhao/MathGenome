import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.KernelUniqueness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
noncomputable section
open TopologicalSpace Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
namespace JointExpansions.AN19.Conic
open Coordinate MatrixEstimates
open private lower cone along dil large assemble from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates

def Local.RapidAt_conditional : Expected.RapidAtType := @RapidAt
def Local.liftChart_conditional : Expected.liftChartType := @liftChart

variable {n r : ℕ} {U : Set (E n)} {m : ℝ} {a b : Base n → Mat r r} {z : Base n}

lemma singular [NeZero r] (A : Mat r r) (c : ℝ) :
    LeastSingularValueGe A c ↔ c ≤ least A := by
  constructor
  · intro h
    let : Nonempty {v : Vec r // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact le_ciInf fun v => h v.val v.property
  · intro h v hv
    have k := (lower A c).mp h v
    rw [hv,mul_one] at k
    exact k

lemma scalarGe (x : ℂ) (c : ℝ) :
    LeastSingularValueGe (r := 1) (fun _ _ => x) c ↔ c ≤ ‖x‖ := by
  have e : (fun _ _ => x : Mat 1 1) = x • (1 : Mat 1 1) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [e]
  have h (v : Vec 1) (hv : ‖v‖ = 1) :
      ‖Matrix.toEuclideanLin (x • (1 : Mat 1 1)) v‖ = ‖x‖ := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 1) (x • 1) v‖ = _
    rw [map_smul, map_one, smul_apply, one_apply_eq_self, norm_smul,hv,mul_one]
  exact ⟨fun k => (k (EuclideanSpace.single 0 1) (by simp)).trans_eq (h _ (by simp)),
    fun k v hv => k.trans_eq (h v hv).symm⟩

theorem scalar_conditional : Expected.scalar := by
  intro n U m a z
  simp only [EllipticAt, MatrixEllipticAt, EntrywiseSym, scalarGe, forall_const]

lemma bridge [NeZero r] (ha : EntrywiseSym (IsSymbol U m) a) :
    MatrixEllipticAt U m a z ↔ elliptic U m a z := by
  simp only [MatrixEllipticAt, ha, true_and, ConicNeighborhood, OpenCone, singular,
    elliptic, and_assoc]
  exact exists_congr fun G => and_congr_right fun _ => and_left_comm

lemma zeroGe (A : Mat 0 0) (c : ℝ) : LeastSingularValueGe A c := by
  intro v hv
  simp [Subsingleton.elim v 0] at hv

lemma emptyRank (ho : IsOpen U) (a : Base n → Mat 0 0) (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    MatrixEllipticAt U m a z := by
  obtain ⟨G,hG,hzG,hc,_⟩ := cone ho hx hz (fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨fun i => Fin.elim0 i,G,⟨⟨hG,hc⟩,hzG⟩,1,1,one_pos,one_pos,fun _ _ _ => zeroGe _ _⟩

theorem principal_conditional : Expected.principal := by
  intro n r U m a p ho h z hx hz
  cases r with
  | zero =>
    exact iff_of_true (emptyRank ho a hx hz) (by rw [Subsingleton.elim (p z) 1]; exact isUnit_one)
  | succ r =>
    refine (bridge ?_).trans (principalCriterion h z hx hz)
    intro i j
    obtain ⟨_,_,k,_⟩ := h i j
    exact k.1

theorem scalarPrincipal_conditional : Expected.scalarPrincipal := by
  intro n U m a p h z hx hz
  obtain ⟨_,_,k,_⟩ := id h
  rw [scalar_conditional, principal_conditional (p := fun w _ _ => p w) k.1.1
    (fun _ _ => h) z hx hz]
  change IsUnit (Matrix.of fun _ _ : Fin 1 => p z) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
  rfl

theorem inverseBounds_conditional : Expected.inverseBounds := by
  refine ⟨?_,stability,inverseEstimates⟩
  intro r A c hc
  cases r with
  | zero =>
    refine iff_of_true (zeroGe _ _) ⟨by rw [Subsingleton.elim A 1]; exact isUnit_one,?_⟩
    rw [Subsingleton.elim (Ring.inverse A) 0,norm_zero]
    positivity
  | succ r => exact (singular A c).trans (inverseCriterion A c hc)


theorem rapidOpen_conditional : Expected.rapidOpen := by
  intro n U K
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨V,m,a,G,h,hz,hr⟩
    filter_upwards [hr.2.1.1.mem_nhds hz] with w hw
    exact ⟨V,m,a,G,h,hw,hr⟩
  · rintro z ⟨V,m,a,G,h,hz,hr⟩
    obtain ⟨hx,hn,hd⟩ := hr.2.1.2 _ hz
    obtain ⟨L,⟨hv,_⟩,_⟩ := id h
    exact ⟨hv hx,hn,fun t ht => ⟨V,m,a,G,h,hd t ht,hr⟩⟩

lemma fullCone (ho : IsOpen U) : OpenCone U (U ×ˢ {ξ : E n | ξ ≠ 0}) :=
  ⟨ho.prod (isOpen_ne_fun continuous_id continuous_const),fun _ h =>
    ⟨h.1,h.2,fun _ ht => ⟨h.1,smul_ne_zero ht.ne' h.2⟩⟩⟩

lemma smoothRapid {f : Sym n} {G : Set (Base n)} (h : Smoothing U f) (hg : OpenCone U G) :
    RapidOnCone U G f := by
  refine ⟨⟨0,h 0⟩,hg,?_⟩
  intro s _ K D hk _ _ hs α β
  rcases D.eq_empty_or_nonempty with rfl | ⟨dir,hdir⟩
  · exact ⟨0,le_rfl,by simp⟩
  obtain ⟨C,hc,hb⟩ := (h s).2.2 K (fun x hx => (hg.2 (x,dir) (hs ⟨hx,hdir⟩)).1) hk α β
  exact ⟨C,hc,fun x hx _ _ _ _ => hb x hx _⟩

lemma smoothZero (ho : IsOpen U) : Smoothing U (0 : Sym n) := by
  intro s
  refine ⟨ho,contDiffOn_const,?_⟩
  intro K _ _ α β
  have e (ds : List (Base n)) : partials ds (0 : Sym n) = 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      change (fun z => fderiv ℝ (partials ds (0 : Sym n)) z v) = _
      rw [ih]
      ext
      simp
  exact ⟨0,le_rfl,by simp [mixed,e]⟩

theorem smoothEmpty_conditional : Expected.smoothEmpty := by
  intro n U K h
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hx,hz,hn⟩
  apply hn
  refine ⟨U,0,0,(U : Set _) ×ˢ {ξ : E n | ξ ≠ 0},⟨K,⟨le_rfl,fun _ => rfl⟩,smoothZero U.isOpen _,0,?_,by simpa using h⟩,
    ⟨hx,hz⟩,smoothRapid (smoothZero U.isOpen) (fullCone U.isOpen)⟩
  intro χ _ φ
  simp [kernelPairing,cutoffKernel,inverseFourier]

open private valBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

lemma weightPos (x : E n) : 0 < rho x := by unfold rho; positivity

lemma lowerLimit {f : Sym n} (h : IsSymbol U (m-1) f) (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    Tendsto (fun y => (rho (dil y).2 ^ m)⁻¹ • f (dil y)) (along z) (𝓝 0) := by
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset h.1 hx
  obtain ⟨M,_,hM⟩ := C01_02.finite_bounds (h.2.2 K hKU hK) 0
  have u : Tendsto (@Prod.fst (Base n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have l : Tendsto (fun y => rho (dil y).2) (along z) atTop := by
    apply tendsto_atTop_mono _ (large hz)
    intro y
    unfold rho
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := M)).div_atTop l)
  filter_upwards [(continuous_fst.continuousAt.tendsto.comp u).eventually
    (mem_interior_iff_mem_nhds.mp hxK)] with y hk
  have d := valBd (hM _ hk (dil y).2)
  change ‖f (dil y)‖ ≤ M * rho (dil y).2 ^ (m-1) at d
  have hp := weightPos (dil y).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (rho (dil y).2 ^ m)⁻¹),
    inv_mul_eq_div, div_le_iff₀ (by positivity)]
  rw [Real.rpow_sub_one hp.ne'] at d
  convert d using 1
  ring

lemma negligible (h : EntrywiseSym (IsSymbol U (m-1)) a) (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    Tendsto (fun y => ‖a (dil y)‖ / rho (dil y).2 ^ m) (along z) (𝓝 0) := by
  have l : Tendsto (fun y => fun i j => (rho (dil y).2 ^ m)⁻¹ • a (dil y) i j)
      (along z) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => lowerLimit (h i j) hx hz
  have k : Tendsto (fun y => (rho (dil y).2 ^ m)⁻¹ • a (dil y)) (along z) (𝓝 0) := by
    have v := (assemble r).continuous.continuousAt.tendsto.comp l
    rw [map_zero] at v
    exact v
  apply (tendsto_zero_iff_norm_tendsto_zero.mp k).congr
  intro y
  have hp := weightPos (dil y).2
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (rho (dil y).2 ^ m)⁻¹),inv_mul_eq_div]


lemma rayElliptic [NeZero r] (ha : EntrywiseSym (IsSymbol U m) a)
    (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    MatrixEllipticAt U m a z ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in along z, c * rho (dil y).2 ^ m ≤ least (a (dil y)) := by
  rw [bridge ha]
  constructor
  · rintro ⟨G,ho,hg,hc,c,R,hp,_,hb⟩
    refine ⟨c,hp,?_⟩
    have u : Tendsto (@Prod.fst (Base n) ℝ) (along z) (𝓝 z) := tendsto_fst
    have t : Tendsto (@Prod.snd (Base n) ℝ) (along z) atTop := tendsto_snd
    filter_upwards [u.eventually (ho.mem_nhds hg), t.eventually (eventually_gt_atTop 0),
      (large hz).eventually (eventually_ge_atTop R)] with y hy ht hr
    exact hb _ ((hc _ hy).2.2 _ ht) hr
  · rintro ⟨c,hc,h⟩
    obtain ⟨G,ho,hg,hcone,R,hR,hb⟩ := cone (ha 0 0).1 hx hz
      (fun w => c * rho w.2 ^ m ≤ least (a w)) h
    exact ⟨G,ho,hg,hcone,c,R,hc,hR,hb⟩

def RayBound (m : ℝ) (a : Base n → Mat r r) (z : Base n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in along z, c * rho (dil y).2 ^ m ≤ least (a (dil y))

lemma rayCompare {W : Set (E n)} [NeZero r]
    (h : EntrywiseSym (IsSymbol W (m-1)) (a-b)) (hw : z.1 ∈ W) (hz : z.2 ≠ 0) :
    RayBound m a z ↔ RayBound m b z := by
  have e (c : ℝ) (hc : 0 < c) :
      ∀ᶠ y in along z, |least (a (dil y)) - least (b (dil y))| ≤
        c / 2 * rho (dil y).2 ^ m := by
    filter_upwards [(negligible h hw hz).eventually
      (gt_mem_nhds (half_pos hc))] with y hy'
    exact (stability _ _).trans ((div_lt_iff₀
      (Real.rpow_pos_of_pos (weightPos (dil y).2) m)).mp hy').le
  constructor <;> rintro ⟨c,hc,hc'⟩ <;> refine ⟨c/2,half_pos hc,?_⟩ <;>
    filter_upwards [hc',e c hc] with y h1 h2 <;> linarith [(abs_le.mp h2).1,(abs_le.mp h2).2]

lemma compare {V W : Set (E n)} (ha : EntrywiseSym (IsSymbol U m) a)
    (hb : EntrywiseSym (IsSymbol V m) b) (h : EntrywiseSym (IsSymbol W (m-1)) (a-b))
    (hx : z.1 ∈ U) (hy : z.1 ∈ V) (hw : z.1 ∈ W) (hz : z.2 ≠ 0) [NeZero r] :
    MatrixEllipticAt U m a z ↔ MatrixEllipticAt V m b z := by
  rw [rayElliptic ha hx hz,rayElliptic hb hy hz]
  exact rayCompare h hw hz

theorem perturbation_conditional : Expected.perturbation := by
  intro n r U m a b ha hb h z
  cases r with
  | zero => rw [Subsingleton.elim a b]
  | succ r =>
    by_cases e : z.1 ∈ U ∧ z.2 ≠ 0
    · exact compare ha hb h e.1 e.1 e.1 e.2
    · constructor <;> rintro ⟨_,G,⟨hg,hz⟩,_⟩ <;>
        exact (e ⟨(hg.2 _ hz).1,(hg.2 _ hz).2.1⟩).elim



section LocalSymbols
variable {X V W D : Opens (E n)} {K : Kernel X} {f g : Sym n} {s : ℝ}

def restrictTo (D : Opens (E n)) (K : Kernel X) : Kernel D :=
  K.comp (TestFunction.monoCLM ℂ)

lemma restrictApply (h : D ≤ X) (φ : KernelTest D) :
    restrictTo D K φ = K (extendKernelTest h φ) := by
  apply congrArg K
  have he : kernelDomain D ≤ kernelDomain X := Set.prod_mono h h
  apply TestFunction.ext
  intro x
  change (TestFunction.monoCLM ℂ φ : KernelTest X) x = φ x
  rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl,he⟩]

lemma restrictSymbol (h : HasLocalLeftSymbol V m K f) (hd : D ≤ V) :
    HasLeftSymbol m (restrictTo D K) f := by
  obtain ⟨L,⟨hv,he⟩,⟨_,hs,hb⟩,A,ha,k,hk,hk'⟩ := h
  refine ⟨⟨D.isOpen,hs.mono (Set.prod_mono hd le_rfl),
    fun B hB => hb B (hB.trans hd)⟩,restrictTo D A,?_,k,
      hk.mono (Set.prod_mono hd hd),?_⟩
  · intro χ hc φ
    rw [restrictApply hd]
    exact ha χ hc (extendKernelTest hd φ)
  · intro φ
    rw [sub_apply, restrictApply (hd.trans hv),restrictApply hd]
    change K (extendKernelTest hv (extendKernelTest hd φ)) - _ = _
    rw [he]
    exact hk' (extendKernelTest hd φ)

lemma overlapSmooth (hu : ProperCalculus.Expected.uniqueSymbol)
    (hf : HasLocalLeftSymbol V m K f) (hg : HasLocalLeftSymbol W s K g) :
    Smoothing ((V ⊓ W : Opens _) : Set _) (f-g) := by
  apply hu (restrictSymbol hf inf_le_left) (restrictSymbol hg inf_le_right)
  rw [sub_self]
  exact ⟨0,contDiffOn_const,by simp [kernelPairing]⟩

open private sm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
lemma partialSub {S : Set (Base n)} (ho : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (ds : List (Base n)) : Set.EqOn (partials ds (f-g)) (partials ds f - partials ds g) S := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons v ds ih =>
    intro w hw
    have ew := ho.mem_nhds hw
    have e : partials ds (f-g) =ᶠ[𝓝 w] partials ds f - partials ds g :=
      Filter.eventually_of_mem ew fun _ hy => ih hy
    have df := ((sm ho hf ds).contDiffAt ew).differentiableAt (by simp)
    have dg := ((sm ho hg ds).contDiffAt ew).differentiableAt (by simp)
    change fderiv ℝ (partials ds (f-g)) w v =
      fderiv ℝ (partials ds f) w v - fderiv ℝ (partials ds g) w v
    rw [e.fderiv_eq,fderiv_sub df dg]
    rfl

lemma rapidTransfer (hf : IsSymbol V m f) (hg : IsSymbol W s g)
    (h : Smoothing ((V ⊓ W : Opens _) : Set _) (f-g))
    (hx : z.1 ∈ V) (hr : RapidAt W g z) : RapidAt V f z := by
  obtain ⟨G,hz,_,⟨ho,hc⟩,hb⟩ := hr
  let D := V ⊓ W
  let H := G ∩ ((D : Set _) ×ˢ (Set.univ : Set (E n)))
  have oh : OpenCone D H := by
    refine ⟨ho.inter (D.isOpen.prod isOpen_univ),fun w hw =>
      ⟨hw.2.1,(hc w hw.1).2.1,fun t ht => ⟨(hc w hw.1).2.2 t ht,hw.2.1,Set.mem_univ _⟩⟩⟩
  refine ⟨H,⟨hz,⟨hx,(hc z hz).1⟩,Set.mem_univ _⟩,⟨m,hf⟩,
    ⟨oh.1,fun w hw => ⟨hw.2.1.1,(oh.2 w hw).2⟩⟩,?_⟩
  intro l hl B A hB hA h1 hsub α β
  obtain ⟨C,hC,hC'⟩ := (smoothRapid h oh).2.2 l hl B A hB hA h1 hsub α β
  obtain ⟨M,hM,hM'⟩ := hb l hl B A hB hA h1 (fun _ hy => (hsub hy).1) α β
  refine ⟨C+M,add_nonneg hC hM,?_⟩
  intro x hxb u hua t ht
  have xd : x ∈ D := (hsub (a := (x,u)) ⟨hxb,hua⟩).2.1
  have e : mixed α β (f-g) (x,t • u) = mixed α β f (x,t • u) - mixed α β g (x,t • u) :=
    partialSub (D.isOpen.prod isOpen_univ)
      (hf.2.1.mono (Set.prod_mono inf_le_left le_rfl))
      (hg.2.1.mono (Set.prod_mono inf_le_right le_rfl)) _ (show (x,t • u) ∈ _ from ⟨xd,trivial⟩)
  have k := hC' x hxb u hua t ht
  rw [e] at k
  rw [add_mul]
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans
    (add_le_add k (hM' x hxb u hua t ht))


lemma localOrder (hf : HasLocalLeftSymbol V m K f) : IsSymbol V m f := by
  obtain ⟨_,_,h,_⟩ := hf
  exact h

theorem representative_conditional (hu : ProperCalculus.Expected.uniqueSymbol) :
    Expected.representative := by
  intro n X V m K f hf z hx
  refine ⟨⟨?_,fun ⟨G,hz,hr⟩ => ⟨V,m,f,G,hf,hz,hr⟩⟩,⟨?_,fun h => ⟨V,f,hf,h⟩⟩⟩
  · rintro ⟨W,s,g,G,hg,hz,hr⟩
    exact rapidTransfer (localOrder hf) (localOrder hg) (overlapSmooth hu hf hg) hx ⟨G,hz,hr⟩
  · rintro ⟨W,g,hg,he⟩
    obtain ⟨_,G,⟨hc,hz⟩,_⟩ := id he
    obtain ⟨hy,hn,_⟩ := hc.2 z hz
    rw [scalar_conditional] at he ⊢
    exact (compare (r := 1) (z := z) (m := m) (U := V) (V := W) (a := fun w _ _ => f w) (b := fun w _ _ => g w)
      (W := ((V ⊓ W : Opens _) : Set _)) (fun _ _ => localOrder hf)
      (fun _ _ => localOrder hg) (fun _ _ => overlapSmooth hu hf hg _) hx hy (And.intro hx hy) hn).mpr he

end LocalSymbols



open P102.U4 (SmoothChart)
open ContinuousLinearMap (adjoint)
section Geometry
variable {X V : Opens (E n)} (F : SmoothChart X V)

lemma chartDiff {x : E n} (hx : x ∈ V) :
    (fderiv ℝ F.invFun (F.toFun x)).comp (fderiv ℝ F.toFun x) = ContinuousLinearMap.id ℝ _ := by
  have d := (F.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have e := (F.inv_smooth.contDiffAt (X.isOpen.mem_nhds (F.mapsTo hx))).differentiableAt (by simp)
  have h : F.invFun ∘ F.toFun =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun y hy => F.left_inv y hy
  rw [← fderiv_comp x e d,h.fderiv_eq,fderiv_id]

lemma dualFormula {x : E n} (hx : x ∈ V) :
    dualInv (fderiv ℝ F.toFun x) = adjoint (fderiv ℝ F.invFun (F.toFun x)) := by
  apply ContinuousLinearMap.inverse_eq
  · rw [← ContinuousLinearMap.adjoint_comp,chartDiff F hx,ContinuousLinearMap.adjoint_id]
  · have h := chartDiff F.symm (F.mapsTo hx)
    change (fderiv ℝ F.toFun (F.invFun (F.toFun x))).comp (fderiv ℝ F.invFun (F.toFun x)) = _ at h
    rw [F.left_inv x hx] at h
    rw [← ContinuousLinearMap.adjoint_comp,h,ContinuousLinearMap.adjoint_id]

lemma chartCancel (hx : z.1 ∈ V) :
    liftChart F.invFun (liftChart F.toFun z) = z := by
  have h := dualFormula F.symm (F.mapsTo hx)
  change dualInv (fderiv ℝ F.invFun (F.toFun z.1)) =
    adjoint (fderiv ℝ F.toFun (F.invFun (F.toFun z.1))) at h
  simp only [liftChart,h,dualFormula F hx,F.left_inv _ hx]
  exact Prod.ext rfl (by
    change adjoint (fderiv ℝ F.toFun z.1) (adjoint (fderiv ℝ F.invFun (F.toFun z.1)) z.2) = _
    have d := congrArg (fun L : EndR n => adjoint L z.2) (chartDiff F hx)
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using d)

lemma liftContinuous (hx : z.1 ∈ V) : ContinuousAt (liftChart F.toFun) z := by
  have c := (F.smooth.continuousOn.continuousAt (V.isOpen.mem_nhds hx)).comp
    (continuous_fst.continuousAt (x := z))
  have d := ((F.inv_smooth.fderiv_of_isOpen (m := ∞) X.isOpen (by simp)).continuousOn.continuousAt
    (X.isOpen.mem_nhds (F.mapsTo hx))).comp (f := F.toFun ∘ Prod.fst) c
  apply (c.prodMk ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp d).clm_apply
    continuous_snd.continuousAt)).congr
  filter_upwards [continuous_fst.continuousAt (V.isOpen.mem_nhds hx)] with w hw
  simp only [liftChart,dualFormula F hw,Function.comp_apply]

end Geometry


open private ratio unit_pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates
lemma chartBound {X V : Opens (E n)} (F : SmoothChart X V) (hx : z.1 ∈ V) (hz : z.2 ≠ 0)
    (hn : (liftChart F.toFun z).2 ≠ 0) (ha : RayBound m a (liftChart F.toFun z)) :
    RayBound m (a ∘ liftChart F.toFun) z := by
  let L := Prod.map (liftChart F.toFun) (id : ℝ → ℝ)
  have t : Tendsto L (along z) (along (liftChart F.toFun z)) :=
    ((liftContinuous F hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
  obtain ⟨c,hc,h⟩ := ha
  have e := (((ratio (z := liftChart F.toFun z)).comp t).div
    (ratio (z := z)) (norm_ne_zero_iff.mpr hz)).rpow_const (p := m)
      (.inl (div_ne_zero (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hz)))
  have hp := Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hz)) m
  refine ⟨c * (_ / 2),mul_pos hc (half_pos hp),?_⟩
  have u : Tendsto (@Prod.snd (Base n) ℝ) (along z) atTop := tendsto_snd
  filter_upwards [t.eventually h,e.eventually (lt_mem_nhds (half_lt_self hp)),
    u.eventually (eventually_gt_atTop 0)] with y hy he ht
  have eq : liftChart F.toFun (dil y) = dil (L y) := by simp [liftChart,dil,L]
  rw [Function.comp_apply,eq]
  apply le_trans _ hy
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (weightPos _) m)).mp
  change _ < (rho (dil (L y)).2 / y.2 / (rho (dil y).2 / y.2)) ^ m at he
  rw [div_div_div_cancel_right₀ ht.ne',Real.div_rpow (weightPos _).le (weightPos _).le] at he
  exact he.le

open Change
open private op from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates
lemma frameBounds [NeZero r] {V : Opens (E n)} {T : E n → Mat r r}
    (h : Frames V T) (hx : z.1 ∈ V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in along z,
      c ≤ least (T (dil y).1) ∧ c ≤ least (T (dil y).1)⁻¹ := by
  have u : Tendsto (@Prod.fst (Base n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have x := continuous_fst.continuousAt.tendsto.comp u
  have l : Tendsto (fun y => fun i j => T (dil y).1 i j) (along z)
      (𝓝 (fun i j => T z.1 i j)) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    ((h.1 i j).continuousOn.continuousAt (V.isOpen.mem_nhds hx)).tendsto.comp x
  have t : Tendsto (fun y => T (dil y).1) (along z) (𝓝 (T z.1)) :=
    (assemble r).continuous.continuousAt.tendsto.comp l
  have hp := (unit_pos _).mp ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (h.2 _ hx)))
  let C := ‖T z.1‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min (least (T z.1)/2) C⁻¹,lt_min (half_pos hp) (inv_pos.mpr hc),?_⟩
  filter_upwards [x.eventually (V.isOpen.mem_nhds hx),
    (tendsto_iff_norm_sub_tendsto_zero.mp t).eventually (gt_mem_nhds (half_pos hp)),
    t.norm.eventually (gt_mem_nhds (show ‖T z.1‖ < C by unfold C; linarith))] with y hy he hb
  let A := T (dil y).1
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (h.2 _ hy)
  change ‖A - T z.1‖ < _ at he
  change ‖A‖ < C at hb
  refine ⟨(min_le_left _ _).trans ?_,(min_le_right _ _).trans ?_⟩
  · change _ ≤ least A
    linarith [(abs_le.mp (stability A (T z.1))).1]
  · apply (lower A⁻¹ _).mpr
    intro v
    rw [inv_mul_le_iff₀ hc]
    have k := (op A).le_opNorm (op A⁻¹ v)
    change ‖(op A * op A⁻¹) v‖ ≤ _ at k
    rw [← map_mul,Matrix.mul_nonsing_inv _ ha,
      map_one,one_apply_eq_self,Matrix.l2_opNorm_toEuclideanCLM] at k
    exact k.trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _))

lemma leastTriple [NeZero r] {A B C : Mat r r} {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (ha : d ≤ least A) (hb : e ≤ least B) (hc : d ≤ least C) :
    d*d*e ≤ least (A*B*C) := by
  refine (lower _ _).mpr fun v => ?_
  rw [map_mul,map_mul]
  change _ ≤ ‖op A (op B (op C v))‖
  calc
    _ = d * (e * (d * ‖v‖)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((lower C _).mp hc v) he.le).trans ((lower B _).mp hb _)) hd.le).trans ((lower A _).mp ha _)



lemma frameRay [NeZero r] {V : Opens (E n)} {T S : E n → Mat r r}
    (ht : Frames V T) (hs : Frames V S) (hx : z.1 ∈ V) :
    RayBound m a z ↔ RayBound m (fun w => (T w.1)⁻¹ * a w * S w.1) z := by
  obtain ⟨d,hd,hT⟩ := frameBounds ht hx
  obtain ⟨e,he,hS⟩ := frameBounds hs hx
  have hp := lt_min hd he
  have u : Tendsto (@Prod.fst (Base n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have x := (continuous_fst.continuousAt.tendsto.comp u).eventually (V.isOpen.mem_nhds hx)
  constructor <;> rintro ⟨c,hc,h⟩ <;>
    refine ⟨min d e * min d e * c,by positivity,?_⟩ <;>
    filter_upwards [hT,hS,h,x] with y hy hys hb hyx <;> rw [mul_assoc]
  · exact leastTriple hp (mul_pos hc (Real.rpow_pos_of_pos (weightPos _) _))
      ((min_le_left _ _).trans hy.2) hb ((min_le_right _ _).trans hys.1)
  · have k := leastTriple hp (mul_pos hc (Real.rpow_pos_of_pos (weightPos _) _))
      ((min_le_left _ _).trans hy.1) hb ((min_le_right _ _).trans hys.2)
    have h1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ht.2 (dil y).1 hyx))
    have h2 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hs.2 (dil y).1 hyx))
    rw [← mul_assoc (T _),← mul_assoc (T _),h1,one_mul,mul_assoc (a _),h2,mul_one] at k
    exact k

theorem ellipticChange_conditional : Expected.ellipticChange := by
  intro n r X V F T S ht hs m a b ha hb z hx hz
  have hy : (liftChart F.toFun z).1 ∈ X := F.mapsTo hx
  have hn : (liftChart F.toFun z).2 ≠ 0 := by
    intro h
    apply hz
    have k := congrArg Prod.snd (chartCancel F hx)
    change dualInv _ (liftChart F.toFun z).2 = z.2 at k
    rw [h,map_zero] at k
    exact k.symm
  cases r with
  | zero => exact iff_of_true (emptyRank X.isOpen _ hy hn) (emptyRank V.isOpen _ hx hz)
  | succ r =>
    have hbs : EntrywiseSym (IsSymbol V m) b := fun i j => (hb i j).1
    rw [rayElliptic ha hy hn,rayElliptic hbs hx hz]
    let g := a ∘ liftChart F.toFun
    refine Iff.trans (b := RayBound m g z) ?_ ((frameRay ht hs hx).trans
      (rayCompare (W := V) (fun i j => (hb i j).2) hx hz))
    refine ⟨chartBound F hx hz hn,?_⟩
    intro h
    have k := chartBound (a := g) F.symm hy hn
      (by change (liftChart F.invFun _).2 ≠ 0; rw [chartCancel F hx]; exact hz)
      (by change RayBound m g (liftChart F.invFun _); rw [chartCancel F hx]; exact h)
    obtain ⟨c,hc,hk⟩ := k
    refine ⟨c,hc,?_⟩
    have u : Tendsto (@Prod.fst (Base n) ℝ) (along (liftChart F.toFun z))
        (𝓝 (liftChart F.toFun z)) := tendsto_fst
    filter_upwards [hk,(continuous_fst.continuousAt.tendsto.comp u).eventually
      (X.isOpen.mem_nhds hy)] with y h1 h2
    change _ ≤ least (a (liftChart F.symm.invFun (liftChart F.symm.toFun (dil y)))) at h1
    rwa [chartCancel F.symm (z := dil y) h2] at h1


section Expansion
open AmplitudeReduction CompactSymbolTransform
variable {G : Set (Base n)} {f g : Sym n} {s : ℝ}

lemma coneOrder (hg : OpenCone U G) (hf : IsSymbol U m f) (hms : m ≤ s) :
    ConeBounds G s f := by
  intro K D hk _ _ hs α β
  rcases D.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · exact ⟨0,le_rfl,by simp⟩
  obtain ⟨C,hc,hb⟩ := hf.2.2 K (fun x hx => (hg.2 (x,u) (hs ⟨hx,hu⟩)).1) hk α β
  refine ⟨C,hc,?_⟩
  intro x hx v _ t _
  apply (hb x hx _).trans
  apply mul_le_mul_of_nonneg_left _ hc
  exact Real.rpow_le_rpow_of_exponent_le (by unfold rho; apply Real.le_sqrt_of_sq_le; nlinarith)
    (sub_le_sub hms le_rfl)

lemma coneAdd (hg : OpenCone U G) (ho : IsOpen U)
    (df : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) (dg : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ))
    (hf : ConeBounds G s f) (hb : ConeBounds G s g) : ConeBounds G s (f+g) := by
  intro K D hk hd h1 hs α β
  obtain ⟨C,hc,hc'⟩ := hf K D hk hd h1 hs α β
  obtain ⟨M,hm,hm'⟩ := hb K D hk hd h1 hs α β
  refine ⟨C+M,add_nonneg hc hm,?_⟩
  intro x hx v hv t ht
  have hy : (x,t • v) ∈ U ×ˢ (Set.univ : Set (E n)) :=
    ⟨(hg.2 (x,v) (hs ⟨hx,hv⟩)).1,trivial⟩
  have e : mixed α β ((f+g)-g) (x,t • v) =
      mixed α β (f+g) (x,t • v) - mixed α β g (x,t • v) :=
    partialSub (ho.prod isOpen_univ) (df.add dg) dg _ hy
  rw [add_sub_cancel_right] at e
  rw [← eq_sub_iff_add_eq.mp e,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc' x hx v hv t ht) (hm' x hx v hv t ht))

lemma rapidExpansion (hf : IsSymbol U m f) (hg : OpenCone U G)
    (p : Amplitude n) (hr : ∀ N : ℕ, 0 < N →
      IsSymbol U (m-N) (f - ∑ α ∈ indices n N, term α p))
    (ht : ∀ α, RapidOnCone U G (term α p)) : RapidOnCone U G f := by
  refine ⟨⟨m,hf⟩,hg,?_⟩
  intro s hs
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (m-s))
  have hn : 0 < N := by exact_mod_cast (le_max_left (0:ℝ) (m-s)).trans_lt hN
  have hsum (I : Finset (MI n)) :
      ContDiffOn ℝ ∞ (∑ α ∈ I, term α p) (U ×ˢ Set.univ) ∧
      ConeBounds G s (∑ α ∈ I, term α p) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨contDiffOn_const,coneOrder hg (smoothZero hf.1 s) le_rfl⟩
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨⟨_,di⟩,_,bi⟩ := ht i
      exact ⟨di.2.1.add ih.1,coneAdd hg hf.1 di.2.1 ih.1 (bi s hs) ih.2⟩
  have h := hr N hn
  have k := hsum (indices n N)
  have e := coneAdd hg hf.1 h.2.1 k.1
    (coneOrder hg h (s := s) (by linarith [le_max_right (0:ℝ) (m-s)])) k.2
  rwa [sub_add_cancel] at e

end Expansion


section Diagonal
open CompactSymbolTransform (Amplitude)
open KernelLimit (smooth_partials pull_partials coords_single)
open private compose from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {H : Set (Base n)} {V : Opens (E n)} {F : E n → E n}
  {p q : Amplitude n} {l : ℝ} {f : Sym n}

def Fast (H : Set (Base n)) (f : Sym n) : Prop :=
  ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ H, ‖f w‖ ≤ C * rho w.2 ^ s

def FastPull (F : E n → E n) (H : Set (Base n)) (f : Sym n) : Prop :=
  ∀ α β, Fast H (mixed α β f ∘ liftChart F)

lemma fastMixed (hf : IsSymbol U m f) (hp : FastPull F H f)
    (hu : ∀ w ∈ H, F w.1 ∈ U) (α β : MI n) : FastPull F H (mixed α β f) := by
  intro γ δ s
  obtain ⟨C,hc,hb⟩ := hp (γ+α) (δ+β) s
  refine ⟨C,hc,fun w hw => ?_⟩
  rw [Function.comp_apply,compose (hf.1.prod isOpen_univ)
    (show liftChart F w ∈ U ×ˢ Set.univ from ⟨hu w hw,trivial⟩) hf.2.1]
  exact hb w hw

lemma fastDerivatives (hf : IsSymbol U m f) (hp : FastPull F H f)
    (hu : ∀ w ∈ H, F w.1 ∈ U) (i : Fin n) :
    FastPull F H (dx i f) ∧ FastPull F H (dξ i f) := by
  have e : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  have x := fastMixed hf hp hu (Pi.single i 1) 0
  have y := fastMixed hf hp hu 0 (Pi.single i 1)
  simp only [mixed,e,coords_single,List.replicate_one,List.map_cons,List.map_nil,
    List.nil_append,List.append_nil] at x y
  exact ⟨x,y⟩

/-- Every summand contains a pulled-back factor with rapid derivatives. -/
inductive Decays (V : Opens (E n)) (F : E n → E n) (H : Set (Base n)) :
    ℝ → Amplitude n → Prop
  | zero (m : ℝ) : Decays V F H m 0
  | pull {U : Set (E n)} {f : Sym n} {m : ℝ}
      (hf : Set.MapsTo F V U) (ha : IsSymbol U m f) (hp : FastPull F H f) :
      Decays V F H m (f ∘ coord F)
  | times {l m : ℝ} {p q : Amplitude n} :
      Coordinate.Order V F l p → Decays V F H m q → Decays V F H (l+m) (p*q)
  | add {m : ℝ} {p q : Amplitude n} :
      Decays V F H m p → Decays V F H m q → Decays V F H m (p+q)
  | congr {m : ℝ} {p q : Amplitude n} :
      Decays V F H m p → Set.EqOn p q (domain V) → Decays V F H m q

lemma Decays.order (hp : Decays V F H m p) : Coordinate.Order V F m p := by
  induction hp with
  | zero => exact .zero _
  | pull hf ha _ => exact .pull hf ha
  | times h _ ih => exact h.mul ih
  | add _ _ i j => exact i.add j
  | congr _ e i => exact i.congr e

lemma Decays.sum {ι : Type} (s : Finset ι) {g : ι → Amplitude n}
    (hg : ∀ i, Decays V F H m (g i)) : Decays V F H m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hg i) ih

def diagonal (n : ℕ) : Base n →L[ℝ] Arg n :=
  (ContinuousLinearMap.fst ℝ (E n) (E n)).prod (ContinuousLinearMap.id ℝ _)

lemma Decays.fast (hp : Decays V F H m p) (h : Patch V F)
    {K : Set (E n)} (hk : IsCompact K) (hs : K ⊆ V) (hx : ∀ w ∈ H, w.1 ∈ K) :
    Fast H (p ∘ diagonal n) := by
  induction hp with
  | zero => exact fun _ => ⟨0,le_rfl,by simp⟩
  | @pull U f m hf ha hr =>
    have e : (f ∘ coord F) ∘ diagonal n = mixed 0 0 f ∘ liftChart F := by
      funext w
      change f (F w.1,dualInv (meanDF F (w.1,w.1)) w.2) = _
      rw [meanDF_diag]
      have ez : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
      simp [mixed,ez,partials,liftChart]
    rw [e]
    exact hr 0 0
  | @times l m p q ho _ ih =>
    intro s
    obtain ⟨A,hA,ha⟩ := ho.bound h (Set.prod_mono hs hs) (hk.prod hk)
    obtain ⟨B,hB,hb⟩ := ih (s-l)
    refine ⟨A*B,by positivity,fun w hw => ?_⟩
    rw [Function.comp_apply,Pi.mul_apply,norm_mul]
    refine (mul_le_mul (ha (w.1,w.1) ⟨hx w hw,hx w hw⟩ w.2) (hb w hw)
      (norm_nonneg _) (by have := weightPos w.2; positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.rpow_add (weightPos _),add_sub_cancel]
  | add _ _ i j =>
    intro s
    obtain ⟨A,hA,ha⟩ := i s
    obtain ⟨B,hB,hb⟩ := j s
    refine ⟨A+B,by positivity,fun w hw => ?_⟩
    rw [Function.comp_apply,Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha w hw) (hb w hw))
  | congr _ e i =>
    intro s
    obtain ⟨A,hA,ha⟩ := i s
    refine ⟨A,hA,fun w hw => ?_⟩
    rw [Function.comp_apply,← e (show diagonal n w ∈ domain V from
      ⟨hs (hx w hw),hs (hx w hw),trivial⟩)]
    exact ha w hw


lemma Decays.deriv (hp : Decays V F H m p) (h : Patch V F) (hx : ∀ w ∈ H, w.1 ∈ V)
    {v : Arg n} {d : ℝ} (hv : Direction v d) : Decays V F H (m-d) (Dv v p) := by
  have diff {k : ℝ} {a : Amplitude n} (ha : Coordinate.Order V F k a)
      {w : Arg n} (hw : w ∈ domain V) :=
    ((ha.regular h).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
  induction hp with
  | zero => apply (Decays.zero _).congr; intro w _; simp [Dv]
  | @pull U f m hf ha hr =>
    have g := fastDerivatives ha hr (fun w hw => hf (hx w hw))
    have ax := Decays.sum Finset.univ fun i => Decays.times (first_order h hv i)
      (Decays.pull hf (deriv_symbols ha i).1 (g i).1)
    have ay := Decays.sum Finset.univ fun i => Decays.times (second_order h hv i)
      (Decays.pull hf (deriv_symbols ha i).2 (g i).2)
    rw [show 0-d+m = m-d by ring] at ax
    rw [show 1-d+(m-1) = m-d by ring] at ay
    apply (ax.add ay).congr
    intro w hw
    have hd := (ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds
      (show coord F w ∈ U ×ˢ Set.univ from ⟨hf hw.1,trivial⟩))).differentiableAt (by simp)
    have hc := ((coord_smooth h).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
    unfold Dv
    rw [fderiv_comp w hd hc,ContinuousLinearMap.comp_apply,decompose]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Function.comp_apply]
  | @times l m p q ho hq ih =>
    have a := Decays.times (ho.derivative h hv) hq
    have b := Decays.times ho ih
    rw [show l-d+m=l+m-d by ring] at a
    rw [show l+(m-d)=l+m-d by ring] at b
    apply (a.add b).congr
    intro w hw
    unfold Dv
    rw [fderiv_mul (diff ho hw) (diff hq.order hw)]
    simp [mul_comm,add_comm]
  | add a b ia ib =>
    apply (ia.add ib).congr
    intro w hw
    unfold Dv
    rw [fderiv_add (diff a.order hw) (diff b.order hw)]
    rfl
  | congr _ e ih =>
    apply ih.congr
    intro w hw
    exact DFunLike.congr_fun (e.eventuallyEq_of_mem ((domain_open V).mem_nhds hw)).fderiv_eq v

lemma Decays.word (hp : Decays V F H m p) (h : Patch V F) (hx : ∀ w ∈ H, w.1 ∈ V)
    (ds : List (Arg n)) {d : ℝ} (hv : ∀ v ∈ ds, Direction v d) :
    Decays V F H (m-ds.length*d) (partials ds p) := by
  induction ds with
  | nil => simpa [partials] using hp
  | cons v ds ih =>
    have a := (ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))).deriv h hx
      (hv v List.mem_cons_self)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
      show m - ((ds.length : ℝ) + 1)*d = m-ds.length*d-d by ring]
    exact a

lemma Decays.mixed (hp : Decays V F H m p) (h : Patch V F) (hx : ∀ w ∈ H, w.1 ∈ V)
    (α β : MI n) :
    ∃ q : Amplitude n, Decays V F H (m - Bookkeeping.degree β) q ∧
      Set.EqOn (JointExpansions.AN19.mixed α β (p ∘ diagonal n)) (q ∘ diagonal n)
        ((V : Set _) ×ˢ Set.univ) := by
  let x := (coords α).map (fun v => (v,(0 : E n)))
  let y := (coords β).map (fun v => ((0 : E n),v))
  have a := hp.word h hx (y.map (diagonal n)) (d := 1) (by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact .inr ⟨rfl,rfl⟩)
  have b := a.word h hx (x.map (diagonal n)) (d := 0) (by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact .inl ⟨rfl,rfl⟩)
  have e : y.length = Bookkeeping.degree β := by
    simp [y,Bookkeeping.degree,coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [List.length_map,e,mul_one,mul_zero,sub_zero] at b
  refine ⟨_,b,?_⟩
  intro w hw
  have k := pull_partials (domain_open V) (hp.order.regular h) (diagonal n) (x++y) w
    ⟨hw.1,hw.1,trivial⟩
  rw [List.map_append] at k
  simpa only [JointExpansions.AN19.mixed,x,y,partials,List.foldr_append,Function.comp_apply] using k


lemma Decays.rapid (hp : Decays V F H m p) (h : Patch V F) (hh : OpenCone V H)
    {K : Set (E n)} (hk : IsCompact K) (hs : K ⊆ V) (hx : ∀ w ∈ H, w.1 ∈ K) :
    RapidOnCone V H (p ∘ diagonal n) := by
  have hd : Set.MapsTo (diagonal n) ((V : Set _) ×ˢ Set.univ) (domain V) :=
    fun _ hw => ⟨hw.1,hw.1,trivial⟩
  have hm := hp.mixed h (fun w hw => hs (hx w hw))
  refine ⟨⟨m,V.isOpen,(hp.order.regular h).comp (diagonal n).contDiff.contDiffOn hd,?_⟩,hh,?_⟩
  · intro B hB hbc α β
    obtain ⟨q,hq,e⟩ := hm α β
    obtain ⟨C,hc,hb⟩ := hq.order.bound h (Set.prod_mono hB hB) (hbc.prod hbc)
    refine ⟨C,hc,fun x hxb ξ => ?_⟩
    rw [e (show (x,ξ) ∈ (V : Set _) ×ˢ Set.univ from ⟨hB hxb,trivial⟩)]
    exact hb (x,x) ⟨hxb,hxb⟩ ξ
  · intro s _ B D _ _ _ hBD α β
    obtain ⟨q,hq,e⟩ := hm α β
    obtain ⟨C,hc,hb⟩ := hq.fast h hk hs hx (s-Bookkeeping.degree β)
    refine ⟨C,hc,fun x hxb u hu t ht => ?_⟩
    have hw := hh.2 (x,u) (hBD ⟨hxb,hu⟩)
    rw [e (show (x,t • u) ∈ (V : Set _) ×ˢ Set.univ from ⟨hw.1,trivial⟩)]
    exact hb _ (hw.2.2 t ht)

open AmplitudeReduction
lemma Decays.termRapid (hp : Decays V F H m p) (h : Patch V F) (hh : OpenCone V H)
    {K : Set (E n)} (hk : IsCompact K) (hs : K ⊆ V) (hx : ∀ w ∈ H, w.1 ∈ K)
    (α : MI n) : RapidOnCone V H (term α p) := by
  let c := (-Complex.I) ^ Bookkeeping.degree α / ∏ i, (Nat.factorial (α i) : ℂ)
  have hv : ∀ w ∈ H, w.1 ∈ V := fun w hw => hs (hx w hw)
  have a := hp.word h hv ((coords α).map (fun v => ((0 : E n),v,(0 : E n)))) (d := 0)
    (by
      intro v hv'
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv'
      exact .inl ⟨rfl,rfl⟩)
  have b := a.word h hv ((coords α).map (fun v => ((0 : E n),(0 : E n),v))) (d := 1)
    (by
      intro v hv'
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv'
      exact .inr ⟨rfl,rfl⟩)
  have k := (Decays.times (Coordinate.Order.smooth (contDiffOn_const (c := c))) b).rapid h hh hk hs hx
  unfold term
  simp only [partials,List.foldr_append]
  exact k

lemma framedDecay {r s : ℕ} {a : Base n → Mat r s} {T : E n → Mat r r}
    {S : E n → Mat s s} (h : Patch V F) (hf : Set.MapsTo F V U)
    (ht : Frames V T) (hs : Frames V S) (ha : EntrywiseSym (IsSymbol U m) a)
    (hr : EntrywiseSym (FastPull F H) a) (half : Bool) (i : Fin r) (j : Fin s) :
    Decays V F H m (transport F (framed half F a T S i j)) := by
  let c (d : Fin s) (k : Fin r) (x : Base n) :=
    (T x.1)⁻¹ i k * S x.2 d j * density half F x
  have g (d : Fin s) (k : Fin r) : ContDiffOn ℝ ∞ (c d k) (kernelDomain V) :=
    (((inverse_smooth ht.1 ht.2 i k).comp contDiffOn_fst (fun _ hw => hw.1)).mul
      ((hs.1 d j).comp contDiffOn_snd (fun _ hw => hw.2))).mul (density_smooth h half)
  have e := Decays.sum Finset.univ fun d => Decays.sum Finset.univ fun k =>
    Decays.times (Coordinate.Order.smooth (g d k)) (Decays.pull hf (ha k d) (hr k d))
  rw [zero_add] at e
  apply e.congr
  intro w _
  simp only [transport,framed,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply,
    Function.comp_apply,c,coord,base,density,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  ring


def unitDir (v : E n) := ‖v‖⁻¹ • v

lemma unitNorm {v : E n} (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  simp [unitDir,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma unitScale (v : E n) {t : ℝ} (ht : 0 < t) : unitDir (t • v) = unitDir v := by
  unfold unitDir
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,mul_smul,inv_smul_smul₀ ht.ne']

lemma dualNe (h : Patch V F) {w : Base n} (hw : w.1 ∈ V) (hn : w.2 ≠ 0) :
    (liftChart F w).2 ≠ 0 := by
  intro e
  have d := transpose_dualInv (h.2.2 (w.1,w.1) ⟨hw,hw⟩) w.2
  rw [meanDF_diag] at d
  change dualInv (fderiv ℝ F w.1) w.2 = 0 at e
  rw [e,map_zero] at d
  exact hn d.symm

lemma liftPatchContinuous (h : Patch V F) (hx : z.1 ∈ V) :
    ContinuousAt (liftChart F) z := by
  have hc := (coord_smooth h).continuousOn.continuousAt ((domain_open V).mem_nhds
    (show diagonal n z ∈ domain V from ⟨hx,hx,trivial⟩))
  have e : liftChart F = coord F ∘ diagonal n := by
    funext w
    change (_,_) = (F w.1,dualInv (meanDF F (w.1,w.1)) w.2)
    rw [meanDF_diag]
  rw [e]
  exact hc.comp (diagonal n).continuous.continuousAt

lemma pullFast {K B A : Set (E n)} {G : Set (Base n)} (h : Patch V F)
    (hk : IsCompact K) (hs : K ⊆ V) (hx : ∀ w ∈ H, w.1 ∈ K)
    (ha : IsCompact A) (hb : IsClosed B) (h1 : ∀ u ∈ B, ‖u‖ = 1)
    (hsu : A ×ˢ B ⊆ G) (hr : RapidOnCone U G f)
    (hw : ∀ w ∈ H, F w.1 ∈ A ∧ (liftChart F w).2 ≠ 0 ∧ unitDir (liftChart F w).2 ∈ B) :
    FastPull F H f := by
  intro α β s
  let t := min (-1) s
  obtain ⟨C,hC,hc⟩ := hr.2.2 t (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    A B ha hb h1 hsu α β
  obtain ⟨M,hM,hm⟩ := weight_comparison h (Set.prod_mono hs hs) (hk.prod hk) s
  refine ⟨C*M,by positivity,fun w hwh => ?_⟩
  obtain ⟨hxw,hn,hu⟩ := hw w hwh
  have e := hc _ hxw _ hu _ (norm_pos_iff.mpr hn)
  rw [unitDir,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at e
  have b := hm (w.1,w.1) ⟨hx w hwh,hx w hwh⟩ w.2
  rw [meanDF_diag] at b
  rw [mul_assoc]
  refine e.trans (mul_le_mul_of_nonneg_left (le_trans ?_ b) hC)
  apply Real.rpow_le_rpow_of_exponent_le
  · unfold rho; apply Real.le_sqrt_of_sq_le; nlinarith
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (min_le_right _ _)

lemma commonCone {r s : ℕ} {a : Base n → Mat r s}
    (h : Patch V F) (hx : z.1 ∈ V) (hn : z.2 ≠ 0)
    (hr : ∀ i j, RapidAt U (fun w => a w i j) (liftChart F z)) :
    ∃ H K, z ∈ H ∧ OpenCone V H ∧ IsCompact K ∧ K ⊆ (V : Set _) ∧
      (∀ w ∈ H, w.1 ∈ K) ∧ EntrywiseSym (FastPull F H) a := by
  choose G hz hg using hr
  let u := unitDir (liftChart F z).2
  have h0 := dualNe h hx hn
  have ev : ∀ᶠ y in 𝓝 (F z.1,u), ∀ i j, y ∈ G i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (hg i j).2.1.1.mem_nhds (((hg i j).2.1.2 _ (hz i j)).2.2 _
      (inv_pos.mpr (norm_pos_iff.mpr h0)))
  obtain ⟨X,Y,hX,hx',hY,hy',hxy⟩ := mem_nhds_prod_iff'.mp ev
  obtain ⟨A,ha,hza,has⟩ := exists_compact_subset hX hx'
  obtain ⟨B,hb,hzb,hbs⟩ := exists_compact_subset hY hy'
  obtain ⟨K,hk,hzk,hks⟩ := exists_compact_subset V.isOpen hx
  let H := {w : Base n | w.1 ∈ interior K ∧ w.2 ≠ 0 ∧ F w.1 ∈ interior A ∧
    unitDir (liftChart F w).2 ∈ interior B}
  have hkv (w : Base n) (hw : w ∈ H) : w.1 ∈ V := hks (interior_subset hw.1)
  refine ⟨H,K,⟨hzk,hn,hza,hzb⟩,⟨?_,?_⟩,hk,hks,fun _ hw => interior_subset hw.1,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have c := liftPatchContinuous h (hkv w hw)
    have d : ContinuousAt (fun y => unitDir (liftChart F y).2) w :=
      (c.snd.norm.inv₀ (norm_ne_zero_iff.mpr (dualNe h (hkv w hw) hw.2.1))).smul c.snd
    exact (continuous_fst.continuousAt.eventually (isOpen_interior.mem_nhds hw.1)).and
      ((continuous_snd.continuousAt.eventually
        ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hw.2.1)).and
        ((c.fst.eventually (isOpen_interior.mem_nhds hw.2.2.1)).and
          (d.eventually (isOpen_interior.mem_nhds hw.2.2.2))))
  · intro w hw
    refine ⟨hkv _ hw,hw.2.1,fun t ht => ⟨hw.1,smul_ne_zero ht.ne' hw.2.1,hw.2.2.1,?_⟩⟩
    simp only [liftChart,map_smul,unitScale _ ht]
    exact hw.2.2.2
  · intro i j
    refine pullFast h hk hks (fun _ hw => interior_subset hw.1) ha
      (hb.isClosed.inter (Metric.isClosed_sphere (x := 0) (ε := 1)))
      (fun v hv => by simpa using hv.2) ?_ (hg i j) ?_
    · intro w hw
      exact hxy (a := w) ⟨has hw.1,hbs hw.2.1⟩ i j
    · intro w hw
      have e := dualNe h (hkv _ hw) hw.2.1
      exact ⟨interior_subset hw.2.2.1,e,interior_subset hw.2.2.2,by simpa using unitNorm e⟩


lemma framedRapid {r s : ℕ} {a : Base n → Mat r s} {T : E n → Mat r r}
    {S : E n → Mat s s} (h : Patch V F) (hf : Set.MapsTo F V U)
    (ht : Frames V T) (hs : Frames V S) (ha : EntrywiseSym (IsSymbol U m) a)
    (half : Bool) (i : Fin r) (j : Fin s) (hx : z.1 ∈ V) (hn : z.2 ≠ 0)
    (hb : IsSymbol V m f)
    (he : ∀ N : ℕ, 0 < N → IsSymbol V (m-N)
      (f - ∑ α ∈ indices n N, term α (transport F (framed half F a T S i j))))
    (hr : ∀ k d, RapidAt U (fun w => a w k d) (liftChart F z)) :
    ∃ G, z ∈ G ∧ RapidOnCone V G f ∧
      ∀ α, RapidOnCone V G (term α (transport F (framed half F a T S i j))) := by
  obtain ⟨G,K,hz,hg,hk,hkv,hxk,hg'⟩ := commonCone h hx hn hr
  have b := (framedDecay h hf ht hs ha hg' half i j).termRapid h hg hk hkv hxk
  exact ⟨G,hz,rapidExpansion hb hg _ he b,b⟩

end Diagonal

section Reduction
open JointAnalysis.AN07 (pullTest productOpen splitCoords kernelUniqueness)
open AmplitudeReduction CompactSymbolTransform
variable {V D : Opens (E n)} {K L : Kernel V}

lemma tensorExt (e : ∀ u v, kernelAction K u v = kernelAction L u v) : K = L := by
  let P : TestSpace (productOpen V V) →L[ℂ] KernelTest V :=
    pullTest ℂ (splitCoords n n).symm (fun x hx => by
      change splitCoords n n ((splitCoords n n).symm x) ∈ (kernelDomain V : Set _) at hx
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hx)
  let Q : KernelTest V →L[ℂ] TestSpace (productOpen V V) :=
    pullTest ℂ (splitCoords n n) (fun _ hx => hx)
  have h : K.comp P = L.comp P := by
    apply kernelUniqueness n n V V
    intro v u φ he
    have t : P φ = kernelTensor v u := by
      apply TestFunction.ext
      intro x
      change φ ((splitCoords n n).symm x) = v x.1 * u x.2
      rw [he,ContinuousLinearEquiv.apply_symm_apply]
    change K (P φ) = L (P φ)
    rw [t]
    exact e u v
  apply ContinuousLinearMap.ext
  intro φ
  have t : P (Q φ) = φ := by
    apply TestFunction.ext
    intro x
    change φ (splitCoords n n ((splitCoords n n).symm x)) = φ x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have d := DFunLike.congr_fun h (Q φ)
  change K (P (Q φ)) = L (P (Q φ)) at d
  rwa [t] at d

lemma eqPartials {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (ho : IsOpen S) {f g : X → ℂ} (he : Set.EqOn f g S) (ds : List X) :
    Set.EqOn (partials ds f) (partials ds g) S := by
  induction ds with
  | nil => exact he
  | cons v ds ih =>
    intro x hx
    exact DFunLike.congr_fun (ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq v

lemma symbolFromGlobal {f g : Sym n} (h : IsSymbol Set.univ m f)
    (e : Set.EqOn f g ((D : Set _) ×ˢ Set.univ)) : IsSymbol D m g := by
  refine ⟨D.isOpen,(h.2.1.mono (Set.prod_mono (Set.subset_univ _) le_rfl)).congr e.symm,?_⟩
  intro B hs hk α β
  obtain ⟨C,hc,hb⟩ := h.2.2 B (Set.subset_univ _) hk α β
  refine ⟨C,hc,fun x hx ξ => ?_⟩
  have d : mixed α β f (x,ξ) = mixed α β g (x,ξ) :=
    eqPartials (D.isOpen.prod isOpen_univ) e _ ⟨hs hx,trivial⟩
  rw [← d]
  exact hb _ hx _

lemma reducedLeft {p : Amplitude n} {B : Set (E n)}
    (h : Reduced V m p K) (hk : IsCompact B) (hs : B ⊆ V) (hd : (D : Set _) ⊆ B) :
    ∃ f : Sym n, IsSymbol D m f ∧ IsAmplitudeKernel (KernelLimit.left f) (restrictTo D K) ∧
      ∀ N : ℕ, 0 < N → IsSymbol D (m-N) (f - ∑ α ∈ indices n N, term α p) := by
  have dv : D ≤ V := hd.trans hs
  obtain ⟨_,q,_,_,_,he,hq,hr,_,ha⟩ := h B hs hk
  have hf : IsSymbol D m (symbol q) := symbolFromGlobal hq (Set.eqOn_refl _ _)
  refine ⟨symbol q,hf,?_,?_⟩
  · obtain ⟨R,hR,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude hf)
    suffices restrictTo D K = R by rwa [this]
    apply tensorExt
    intro u v
    rw [KernelLimit.agreement hf hR]
    let ext (w : TestSpace D) : TestSpace V :=
      ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans dv⟩
    unfold kernelAction
    rw [restrictApply dv]
    exact ha (ext u) (ext v) (u.tsupport_subset.trans hd) (v.tsupport_subset.trans hd)
  · have e : Set.EqOn q p (domain D) := by
      intro w hw
      exact (subset_of_mem_nhdsSet he (show (w.1,w.2.1) ∈ B ×ˢ B from ⟨hd hw.1,hd hw.2.1⟩)) w.2.2
    intro N hN
    apply symbolFromGlobal (hr N hN)
    intro w hw
    simp only [remainder,Pi.sub_apply,Finset.sum_apply,term]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    exact congrArg (_ * ·) (eqPartials (domain_open D) e _
      (show (w.1,w.1,w.2) ∈ domain D from ⟨hw.1,hw.1,trivial⟩))

end Reduction


section Transport
open MeasureTheory
open CompactSymbolTransform (Amplitude)
variable {X V D W : Opens (E n)} (F : SmoothChart X V)

def pairMap (F : E n → E n) := Prod.map F F

lemma pairMaps : Set.MapsTo (pairMap F.toFun) (kernelDomain V) (kernelDomain X) :=
  fun _ hw => ⟨F.mapsTo hw.1,F.mapsTo hw.2⟩

lemma pairCont : ContinuousOn (pairMap F.toFun) (kernelDomain V) :=
  (F.smooth.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
    (F.smooth.continuousOn.comp continuousOn_snd (fun _ hz => hz.2))

lemma pairIntegral (g : Base n → ℂ)
    (hs : ∀ x ∉ (kernelDomain X : Set _), g x = 0) :
    (∫ x, g x) = ∫ z in (kernelDomain V : Set _),
      (|(fderiv ℝ F.toFun z.1).det * (fderiv ℝ F.toFun z.2).det| : ℝ) • g (pairMap F.toFun z) := by
  have h : Set.LeftInvOn (pairMap F.invFun) (pairMap F.toFun) (kernelDomain V) :=
    fun z hz => Prod.ext (F.left_inv _ hz.1) (F.left_inv _ hz.2)
  have im : pairMap F.toFun '' (kernelDomain V : Set _) = (kernelDomain X : Set _) :=
    Set.Subset.antisymm (pairMaps F).image_subset (fun z hz =>
      ⟨pairMap F.invFun z,pairMaps F.symm hz,Prod.ext (F.right_inv _ hz.1) (F.right_inv _ hz.2)⟩)
  let A (z : Base n) := (fderiv ℝ F.toFun z.1).prodMap (fderiv ℝ F.toFun z.2)
  have d : ∀ z ∈ (kernelDomain V : Set _),
      HasFDerivWithinAt (pairMap F.toFun) (A z) (kernelDomain V) z :=
    fun z hz => (HasFDerivAt.prodMap z (F.hasFDerivAt hz.1) (F.hasFDerivAt hz.2)).hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,← im]
  refine (integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
    (kernelDomain V).isOpen.measurableSet d h.injOn g).trans ?_
  apply setIntegral_congr_fun (kernelDomain V).isOpen.measurableSet
  intro z _
  have he : (A z).det = (fderiv ℝ F.toFun z.1).det * (fderiv ℝ F.toFun z.2).det :=
    LinearMap.det_prodMap _ _
  exact congrArg (fun t : ℝ => |t| • g (pairMap F.toFun z)) he

def oldWeight (half : Bool) (z : Base n) : ℝ :=
  if half then Real.sqrt (F.inverseJacobian z.1 * F.inverseJacobian z.2)
  else F.inverseJacobian z.1

lemma cancelJac {x : E n} (hx : x ∈ V) :
    |(fderiv ℝ F.toFun x).det| * F.inverseJacobian (F.toFun x) = 1 := by
  have h := congrArg ContinuousLinearMap.det (chartDiff F hx)
  change LinearMap.det ((fderiv ℝ F.invFun (F.toFun x)).toLinearMap.comp
    (fderiv ℝ F.toFun x).toLinearMap) = LinearMap.det LinearMap.id at h
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  unfold SmoothChart.inverseJacobian
  rw [mul_comm,← abs_mul,show _ * _ = (1 : ℝ) from h,abs_one]

lemma weightJac (half : Bool) (w : Base n) (hw : w ∈ kernelDomain V) :
    |(fderiv ℝ F.toFun w.1).det * (fderiv ℝ F.toFun w.2).det| *
      oldWeight F half (pairMap F.toFun w) = jac half F.toFun w := by
  have hx := cancelJac F hw.1
  have hy := cancelJac F hw.2
  cases half
  · simp only [oldWeight,jac,Bool.false_eq_true,↓reduceIte,pairMap,Prod.map,abs_mul]
    rw [mul_right_comm,hx,one_mul]
  · simp only [oldWeight,jac,↓reduceIte,pairMap,Prod.map,abs_mul]
    let a := |(fderiv ℝ F.toFun w.1).det| * |(fderiv ℝ F.toFun w.2).det|
    have ha : 0 ≤ a := by unfold a; positivity
    have e : a * (F.inverseJacobian (F.toFun w.1) * F.inverseJacobian (F.toFun w.2)) = 1 := by
      unfold a
      rw [mul_mul_mul_comm,hx,hy,one_mul]
    change a * _ = Real.sqrt a
    conv_lhs => lhs; rw [← Real.sqrt_sq ha]
    rw [← Real.sqrt_mul (sq_nonneg _),sq,mul_assoc,e,mul_one]



variable {r s : ℕ} {T : E n → Mat r r} {S : E n → Mat s s} {half : Bool}
  {i : Fin r} {j : Fin s}

def combine (F : SmoothChart X V) (half : Bool) (T : E n → Mat r r) (S : E n → Mat s s)
    (i : Fin r) (j : Fin s) (k : Fin r → Fin s → Base n → ℂ) (z : Base n) : ℂ :=
  ∑ c, ∑ d, k c d (pairMap F.toFun z) * ((T z.1)⁻¹ i c * S z.2 d j) *
    (jac half F.toFun z : ℂ)

def TransTests (half : Bool) (T : E n → Mat r r) (S : E n → Mat s s)
    (i : Fin r) (j : Fin s) (φ : KernelTest D) (ψ : Fin r → Fin s → KernelTest X) : Prop :=
  ∀ c d, ⇑(ψ c d) = (kernelDomain X : Set _).indicator (fun z =>
    let t := F.invFun z.1
    let u := F.invFun z.2
    (T t)⁻¹ i c * S u d j * φ (t,u) * (oldWeight F half z : ℂ))

variable {F} {φ : KernelTest D} {ψ : Fin r → Fin s → KernelTest X}

lemma testsSupport (hd : D ≤ V) (hf : Set.MapsTo F.toFun D W)
    (ht : TransTests F half T S i j φ ψ) (c : Fin r) (d : Fin s) :
    tsupport (ψ c d) ⊆ kernelDomain W := by
  have hs : tsupport φ ⊆ kernelDomain V :=
    φ.tsupport_subset.trans (Set.prod_mono hd hd)
  have h : tsupport (ψ c d) ⊆ pairMap F.toFun '' tsupport φ := by
    apply closure_minimal _ (φ.hasCompactSupport.image_of_continuousOn
      ((pairCont F).mono hs)).isClosed
    intro x hx
    change ψ c d x ≠ 0 at hx
    have hu := (ψ c d).tsupport_subset (subset_tsupport _ hx)
    rw [ht c d,Set.indicator_of_mem hu] at hx
    refine ⟨pairMap F.invFun x,subset_tsupport φ ?_,Prod.ext
      (F.right_inv _ hu.1) (F.right_inv _ hu.2)⟩
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  rintro _ hx
  obtain ⟨y,hy,rfl⟩ := h hx
  exact ⟨hf (φ.tsupport_subset hy).1,hf (φ.tsupport_subset hy).2⟩

def narrowTest (ψ : KernelTest X) (hs : tsupport ψ ⊆ kernelDomain W) : KernelTest W :=
  ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hs⟩

lemma testInt {k : Base n → ℂ} (hk : ContinuousOn k (kernelDomain W))
    (ψ : KernelTest X) (hs : tsupport ψ ⊆ kernelDomain W) :
    Integrable (fun z => k z * ψ z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ tsupport ψ
    · exact (hk.continuousAt ((kernelDomain W).isOpen.mem_nhds (hs h))).mul
        ψ.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  · exact ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

lemma sumIntegral {α ι κ : Type} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [Fintype κ]
    (g : ι → κ → α → ℂ) (hg : ∀ i j, Integrable (g i j) μ) :
    (∑ i, ∑ j, ∫ z, g i j z ∂μ) = ∫ z, ∑ i, ∑ j, g i j z ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hg i j)).symm

lemma pairCombine (hd : D ≤ V) (hf : Set.MapsTo F.toFun D W)
    (ht : TransTests F half T S i j φ ψ)
    {k : Fin r → Fin s → Base n → ℂ} (hk : ∀ c d, ContinuousOn (k c d) (kernelDomain W)) :
    (∑ c, ∑ d, kernelPairing (k c d) (ψ c d)) =
      kernelPairing (combine F half T S i j k) φ := by
  let g := fun c d z => k c d z * ψ c d z
  have hi (c d) : Integrable (g c d) := testInt (hk c d) _ (testsSupport hd hf ht c d)
  have hs (x : Base n) (hx : x ∉ kernelDomain X) : ∑ c, ∑ d, g c d x = 0 := by
    have he (c d) : ψ c d x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx ((ψ c d).tsupport_subset h))
    simp [g,he]
  change (∑ c, ∑ d, ∫ z, g c d z) = ∫ z, combine F half T S i j k z * φ z
  rw [sumIntegral g hi,pairIntegral F _ hs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (kernelDomain V : Set _))
      (f := fun z => combine F half T S i j k z * φ z) (by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun he =>
          hz (Set.prod_mono hd hd (φ.tsupport_subset he))),mul_zero])]
  apply setIntegral_congr_fun (kernelDomain V).isOpen.measurableSet
  intro w hw
  simp only [combine,Finset.smul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  have hφ := congrFun (ht c d) (pairMap F.toFun w)
  rw [Set.indicator_of_mem (pairMaps F hw)] at hφ
  change ψ c d _ = (T (F.invFun (F.toFun w.1)))⁻¹ i c * S (F.invFun (F.toFun w.2)) d j *
    φ (F.invFun (F.toFun w.1),F.invFun (F.toFun w.2)) * _ at hφ
  rw [F.left_inv _ hw.1,F.left_inv _ hw.2] at hφ
  unfold g
  rw [hφ,Complex.real_smul,← weightJac F half w hw,Complex.ofReal_mul]
  ring


variable {a : Base n → Mat r s} {χ : E n → ℂ} {ε : ℝ}

def entryCut (a : Base n → Mat r s) (χ : E n → ℂ) (ε : ℝ)
    (c : Fin r) (d : Fin s) : Base n → ℂ :=
  cutoffKernel (KernelLimit.left (fun w => a w c d)) χ ε

lemma entryCont (ha : EntrywiseSym (IsSymbol W m) a)
    (hc : FrequencyCutoff χ) (he : ε ≠ 0) (c : Fin r) (d : Fin s) :
    ContinuousOn (entryCut a χ ε c d) (kernelDomain W) := by
  intro z hz
  exact (KernelLimit.cutoff_d (U := W) (KernelLimit.leftAmplitude (U := W)
    (ha c d)).2.1 hc he hz).1.continuousAt.continuousWithinAt

lemma originalSum (ha : EntrywiseSym (IsSymbol W m) a)
    (hc : FrequencyCutoff χ) (he : ε ≠ 0) (w : Base n) (hw : F.toFun w.1 ∈ W) :
    combine F half T S i j (entryCut a χ ε) w =
      original F.toFun (framed half F.toFun a T S i j) χ ε w := by
  let phase := KernelLimit.wave (F.toFun w.1 - F.toFun w.2)
  let x := F.toFun w.1
  let g (c : Fin r) (d : Fin s) (ξ : E n) := phase ξ * (a (x,ξ) c d * χ (ε • ξ))
  have hg (c d) : Integrable (g c d) := by
    have h₁ : Continuous (fun ξ => a (x,ξ) c d) :=
      (ha c d).2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hw,trivial⟩)
    have h₂ : HasCompactSupport (fun ξ => χ (ε • ξ)) :=
      hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε he)
    have cg : Continuous (g c d) := (KernelLimit.wave_freq (F.toFun w.1 - F.toFun w.2)).continuous.mul
      (h₁.mul (hc.1.continuous.comp ((continuous_const (y := ε)).smul continuous_id)))
    apply cg.integrable_of_hasCompactSupport
    apply h₂.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun ξ hξ => right_ne_zero_of_mul (right_ne_zero_of_mul hξ)
  let J : ℂ := jac half F.toFun w
  let B : ℂ := ((2 * (Real.pi : ℂ)) ^ n)⁻¹
  let f (d : Fin s) (c : Fin r) (ξ : E n) :=
    B * g c d ξ * ((T w.1)⁻¹ i c * S w.2 d j) * J
  have e := sumIntegral (μ := volume) f (fun d c => (((hg c d).const_mul B).mul_const _).mul_const J)
  rw [Finset.sum_comm] at e
  simp only [f,integral_mul_const,integral_const_mul] at e
  refine e.trans ?_
  unfold original inverseFourier euclideanVolume
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [framed,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,g,phase,KernelLimit.wave,x,B,J]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma jacContDiff (F : SmoothChart X V) (half : Bool) :
    ContDiffOn ℝ ∞ (jac half F.toFun) (kernelDomain V) := by
  have e := F.symm.inverseJacobian_smooth
  have x : ContDiffOn ℝ ∞ (fun z : Base n => |(fderiv ℝ F.toFun z.1).det|) (kernelDomain V) :=
    e.comp contDiffOn_fst (fun _ hz => hz.1)
  have y : ContDiffOn ℝ ∞ (fun z : Base n => |(fderiv ℝ F.toFun z.2).det|) (kernelDomain V) :=
    e.comp contDiffOn_snd (fun _ hz => hz.2)
  cases half
  · exact y
  · unfold jac
    simp only [↓reduceIte,abs_mul]
    exact (x.mul y).sqrt fun z hz =>
      mul_ne_zero (abs_ne_zero.mpr (F.symm.inv_det_ne_zero hz.1))
        (abs_ne_zero.mpr (F.symm.inv_det_ne_zero hz.2))

lemma combineSmooth (hd : D ≤ V) (hf : Set.MapsTo F.toFun D W)
    (ht : Frames V T) (hs : Frames V S) {k : Fin r → Fin s → Base n → ℂ}
    (hk : ∀ c d, ContDiffOn ℝ ∞ (k c d) (kernelDomain W)) :
    ContDiffOn ℝ ∞ (combine F half T S i j k) (kernelDomain D) := by
  have d := F.smooth.mono hd
  have h : ContDiffOn ℝ ∞ (pairMap F.toFun) (kernelDomain D) :=
    (d.comp contDiffOn_fst (fun _ hw => hw.1)).prodMk (d.comp contDiffOn_snd (fun _ hw => hw.2))
  apply ContDiffOn.sum
  intro c _
  apply ContDiffOn.sum
  intro l _
  exact (((hk c l).comp h (fun _ hw => ⟨hf hw.1,hf hw.2⟩)).mul
    (((inverse_smooth ht.1 ht.2 i c).comp contDiffOn_fst (fun _ hw => hd hw.1)).mul
      ((hs.1 l j).comp contDiffOn_snd (fun _ hw => hd hw.2)))).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((jacContDiff F half).mono (Set.prod_mono hd hd)))


lemma kernelDecompose {K : MatrixKernel X r s} (ha : ComponentSymbol W m K a) :
    ∃ (A : MatrixKernel W r s) (k : Fin r → Fin s → Base n → ℂ),
      (∀ c d, IsAmplitudeKernel (KernelLimit.left (fun w => a w c d)) (A c d)) ∧
      (∀ c d, ContDiffOn ℝ ∞ (k c d) (kernelDomain W)) ∧
      ∀ c d (φ : KernelTest X) (hs : tsupport φ ⊆ kernelDomain W),
        K c d φ = A c d (narrowTest φ hs) + kernelPairing (k c d) φ := by
  have e (c : Fin r) (d : Fin s) :
      ∃ (R : Kernel W) (k : Base n → ℂ),
        IsAmplitudeKernel (KernelLimit.left (fun w => a w c d)) R ∧
        ContDiffOn ℝ ∞ k (kernelDomain W) ∧
        ∀ (φ : KernelTest X) (hs : tsupport φ ⊆ kernelDomain W),
          K c d φ = R (narrowTest φ hs) + kernelPairing k φ := by
    obtain ⟨L,⟨hw,he⟩,_,R,hR,k,hk,hk'⟩ := ha c d
    refine ⟨R,k,hR,hk,fun φ hs => ?_⟩
    have h := hk' (narrowTest φ hs)
    rw [sub_apply,← he] at h
    exact (sub_eq_iff_eq_add'.mp h)
  choose A k h using e
  exact ⟨A,k,fun c d => (h c d).1,fun c d => (h c d).2.1,fun c d => (h c d).2.2⟩

lemma transportedKernel {K : MatrixKernel X r s} {L : MatrixKernel V r s}
    (ha : ComponentSymbol W m K a) (hd : D ≤ V) (hf : Set.MapsTo F.toFun D W)
    (ht : Frames V T) (hs : Frames V S) (hc : Conjugate half F T S K L)
    {R : Kernel D} (hl : ∀ χ, FrequencyCutoff χ → ∀ φ : KernelTest D,
      Tendsto (fun ε => kernelPairing (original F.toFun (framed half F.toFun a T S i j) χ ε) φ)
        (𝓝[>] 0) (𝓝 (R φ))) : IsSmoothingKernel (restrictTo D (L i j) - R) := by
  obtain ⟨A,k,hA,hk,he⟩ := kernelDecompose ha
  have hsym : EntrywiseSym (IsSymbol W m) a := fun c d => localOrder (ha c d)
  refine ⟨combine F half T S i j k,combineSmooth hd hf ht hs hk,?_⟩
  intro φ
  obtain ⟨ψ,hψ,hL⟩ := hc i j (extendKernelTest hd φ)
  have htest : TransTests F half T S i j φ ψ := hψ
  have hsup := testsSupport hd hf htest
  let θ (c d) := narrowTest (ψ c d) (hsup c d)
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  have e : R φ = ∑ c, ∑ d, A c d (θ c d) := by
    apply tendsto_nhds_unique (hl χ hχ φ)
    have t := tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ => hA c d χ hχ (θ c d)
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have en : ε ≠ 0 := (show 0 < ε from hε).ne'
    refine (pairCombine hd hf htest (entryCont hsym hχ en)).trans ?_
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ tsupport φ
    · rw [originalSum hsym hχ en w (hf (φ.tsupport_subset hw).1)]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  rw [sub_apply,restrictApply hd,hL,e,← pairCombine hd hf htest (fun c d => (hk c d).continuousOn),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact sub_eq_iff_eq_add'.mpr (he c d _ (hsup c d))

end Transport


section FullExpansion
open AmplitudeReduction CompactSymbolTransform
variable {X V D W P : Opens (E n)} {F : SmoothChart X V} {r s : ℕ}
  {T : E n → Mat r r} {S : E n → Mat s s} {half : Bool}
  {K : MatrixKernel X r s} {L : MatrixKernel V r s} {a : Base n → Mat r s}

lemma framesMono (h : Frames V T) (hd : D ≤ V) : Frames D T :=
  ⟨fun i j => (h.1 i j).mono hd,fun x hx => h.2 x (hd hx)⟩

lemma getPatch (h : Coordinate.Expected.patches) (hx : z.1 ∈ V) (hw : F.toFun z.1 ∈ W) :
    ∃ P : Opens (E n), z.1 ∈ P ∧ P ≤ V ∧ Set.MapsTo F.toFun P W ∧ Patch P F.toFun := by
  let B := (V : Set _) ∩ F.toFun ⁻¹' (W : Set _)
  have ho : IsOpen B := F.smooth.continuousOn.isOpen_inter_preimage V.isOpen W.isOpen
  obtain ⟨P,hz,hs,hp⟩ := h ho (F.smooth.mono Set.inter_subset_left) _ ⟨hx,hw⟩
    (F.symm.inv_det_ne_zero hx)
  exact ⟨P,hz,fun _ h => (hs h).1,fun _ h => (hs h).2,hp⟩

lemma oneEntry (hl : Change.Expected.transportLaw) (ht : Frames V T) (hs : Frames V S)
    (hc : Conjugate half F T S K L) (ha : ComponentSymbol W m K a) (hpv : P ≤ V)
    (hf : Set.MapsTo F.toFun P W) (hp : Patch P F.toFun)
    {B : Set (E n)} (hk : IsCompact B) (hb : B ⊆ P) (hd : (D : Set _) ⊆ B)
    (i : Fin r) (j : Fin s) :
    ∃ f : Sym n, HasLocalLeftSymbol D m (L i j) f ∧
      ∀ N : ℕ, 0 < N → IsSymbol D (m-N)
        (f - ∑ α ∈ indices n N, term α (transport F.toFun (framed half F.toFun a T S i j))) := by
  have dt := framesMono ht hpv
  have ds := framesMono hs hpv
  have hsym : EntrywiseSym (IsSymbol W m) a := fun c d => localOrder (ha c d)
  obtain ⟨⟨ham,_,R,hR,hlm⟩,_⟩ := hl.2.2.1 hp hf hsym dt.1 ds.1
    (fun x hx => ⟨dt.2 x hx,ds.2 x hx⟩) half i j
  obtain ⟨k,hk',he⟩ := transportedKernel (R := R) (i := i) (j := j)
    ha hpv hf ht hs hc (fun χ hχ φ => (hlm χ hχ φ).1)
  obtain ⟨f,hsym,hleft,hr⟩ := reducedLeft (hl.2.2.2 ham hR) hk hb hd
  have dp : D ≤ P := hd.trans hb
  have dv := dp.trans hpv
  refine ⟨f,⟨restrictTo D (L i j),⟨dv,fun φ => (restrictApply dv φ).symm⟩,
    hsym,restrictTo D R,hleft,k,hk'.mono (Set.prod_mono dp dp),?_⟩,hr⟩
  intro φ
  have e := he (extendKernelTest dp φ)
  rw [sub_apply,restrictApply hpv] at e
  rw [sub_apply,restrictApply dv,restrictApply dp]
  exact e

theorem expansion_conditional (hl : Change.Expected.transportLaw) : Expected.expansion := by
  intro n r s X V F T S ht hs half m K L _ hc W a ha z hx hw hn
  obtain ⟨P,hzp,hpv,hf,hp⟩ := getPatch hl.1 hx hw
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (P.isOpen.mem_nhds hzp)
  let D : Opens (E n) := ⟨Metric.ball z.1 δ,Metric.isOpen_ball⟩
  have hd : (D : Set _) ⊆ Metric.closedBall z.1 δ := Metric.ball_subset_closedBall
  have dp : D ≤ P := hd.trans hb
  have dv := dp.trans hpv
  have hz : z.1 ∈ D := Metric.mem_ball_self hδ
  have hmap := hf.mono_left dp
  have patchD : Patch D F.toFun :=
    ⟨convex_ball _ _,hp.2.1.mono dp,fun w h => hp.2.2 w ⟨dp h.1,dp h.2⟩⟩
  choose f he hr using oneEntry hl ht hs hc ha hpv hf hp (isCompact_closedBall _ _) hb hd
  let b : Base n → Mat r s := fun w => Matrix.of fun i j => f i j w
  refine ⟨D,b,hz,dv,hmap,patchD,fun i j => he i j,?_⟩
  intro i j
  have hsym : EntrywiseSym (IsSymbol W m) a := fun c d => localOrder (ha c d)
  exact ⟨hr i j,framedRapid patchD hmap (framesMono ht dv) (framesMono hs dv) hsym
    half i j hz hn (localOrder (he i j)) (hr i j)⟩

end FullExpansion


section Invariance
variable {X V D W : Opens (E n)} {F : SmoothChart X V} {r s : ℕ}
  {T : E n → Mat r r} {S : E n → Mat s s} {half : Bool}
  {K : MatrixKernel X r s} {L : MatrixKernel V r s}

lemma localSymbolExists (hr : Change.Expected.reduction) {A : Kernel X} (h : IsPsi m A)
    {x : E n} (hx : x ∈ X) :
    ∃ W : Opens (E n), x ∈ W ∧ ∃ f, HasLocalLeftSymbol W m A f := by
  obtain ⟨P,hp,R,⟨hv,he⟩,p,ha,hk⟩ := h.2 x hx
  obtain ⟨B,hB,hxB,hs⟩ := exists_compact_subset P.isOpen hp
  let D : Opens (E n) := ⟨interior B,isOpen_interior⟩
  have dp : D ≤ P := interior_subset.trans hs
  obtain ⟨f,hf,hR,_⟩ := reducedLeft (D := D) (hr ha hk) hB hs interior_subset
  refine ⟨D,hxB,f,restrictTo D R,⟨dp.trans hv,?_⟩,hf,restrictTo D R,hR,?_⟩
  · intro φ
    rw [restrictApply dp,← he]
    rfl
  · rw [sub_self]
    exact ⟨0,contDiffOn_const,by simp [kernelPairing]⟩

lemma shrinkLeft {A : Kernel X} {f : Sym n} (h : HasLocalLeftSymbol W m A f)
    (hd : D ≤ W) : HasLocalLeftSymbol D m A f := by
  have hsub : W ≤ X := by obtain ⟨_,⟨e,_⟩,_⟩ := h; exact e
  exact ⟨_,⟨hd.trans hsub,fun φ => (restrictApply (hd.trans hsub) φ).symm⟩,restrictSymbol h hd⟩

lemma componentExists (hr : Change.Expected.reduction) (h : EntrywiseKernel (IsPsi m) K)
    {x : E n} (hx : x ∈ X) :
    ∃ W : Opens (E n), x ∈ W ∧ ∃ a, ComponentSymbol W m K a := by
  have e (i : Fin r) (j : Fin s) := localSymbolExists hr (h i j) hx
  choose B hb using e
  choose f hf using fun i j => (hb i j).2
  have ev : ∀ᶠ y in 𝓝 x, ∀ i j, y ∈ B i j := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (B i j).isOpen.mem_nhds (hb i j).1
  obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp ev
  exact ⟨⟨W,ho⟩,hxw,fun w => Matrix.of fun i j => f i j w,
    fun i j => shrinkLeft (hf i j) (fun _ hy => hw hy i j)⟩

lemma rapidForward (hu : ProperCalculus.Expected.uniqueSymbol)
    (hl : Change.Expected.transportLaw)
    (ht : Frames V T) (hs : Frames V S) (hk : EntrywiseKernel (IsPsi m) K)
    (hc : Conjugate half F T S K L) (hx : z.1 ∈ V) (hn : z.2 ≠ 0)
    (hr : ∀ i j, KernelRapidAt (K i j) (liftChart F.toFun z)) :
    ∀ i j, KernelRapidAt (L i j) z := by
  obtain ⟨W,hw,a,ha⟩ := componentExists hl.2.2.2 hk (F.mapsTo hx)
  obtain ⟨D,b,_,_,_,_,hb,he⟩ :=
    expansion_conditional hl F ht hs half m K L hk hc W a ha z hx hw hn
  intro i j
  obtain ⟨G,hz,hg,_⟩ := (he i j).2 fun k d =>
    (representative_conditional hu (ha k d) _ hw).1.mp (hr k d)
  exact ⟨D,m,_,G,hb i j,hz,hg⟩

def backFrame (F : SmoothChart X V) (T : E n → Mat r r) (x : E n) := (T (F.invFun x))⁻¹

lemma framesBack (F : SmoothChart X V) (ht : Frames V T) : Frames X (backFrame F T) := by
  refine ⟨fun i j => (inverse_smooth ht.1 ht.2 i j).comp F.inv_smooth F.inv_mapsTo,?_⟩
  intro x hx
  unfold backFrame
  rw [Matrix.det_nonsing_inv]
  simpa using ht.2 _ (F.inv_mapsTo hx)

lemma backWeight (F : SmoothChart X V) (half : Bool) {w : Base n} (hw : w ∈ kernelDomain X) :
    oldWeight F.symm half (pairMap F.invFun w) * oldWeight F half w = 1 := by
  have hx := cancelJac F.symm hw.1
  have hy := cancelJac F.symm hw.2
  change F.inverseJacobian w.1 * F.symm.inverseJacobian (F.invFun w.1) = 1 at hx
  change F.inverseJacobian w.2 * F.symm.inverseJacobian (F.invFun w.2) = 1 at hy
  cases half
  · exact (mul_comm _ _).trans hx
  · change Real.sqrt (F.symm.inverseJacobian (F.invFun w.1) *
      F.symm.inverseJacobian (F.invFun w.2)) *
      Real.sqrt (F.inverseJacobian w.1 * F.inverseJacobian w.2) = _
    rw [mul_comm,← Real.sqrt_mul (by unfold SmoothChart.inverseJacobian; positivity),
      mul_mul_mul_comm,hx,hy,mul_one,Real.sqrt_one]

lemma frameCancel (A : Mat r r) (B : Mat s s) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (i c : Fin r) (j d : Fin s) (v : ℂ) :
    (∑ u, ∑ l, (A⁻¹ u c * B d l) * (A⁻¹⁻¹ i u * B⁻¹ l j * v)) =
      (if c = i then if d = j then v else 0 else 0) := by
  have e : (A * A⁻¹) i c * (B * B⁻¹) d j * v =
      (if c = i then if d = j then v else 0 else 0) := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)]
    by_cases h : c = i <;> by_cases g : d = j <;> simp [Matrix.one_apply,h,g]; grind
  rw [← e,Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)]
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro l _
  ring


lemma testsCancel (ht : Frames V T) (hs : Frames V S)
    {i : Fin r} {j : Fin s} {φ : KernelTest X} {ψ : Fin r → Fin s → KernelTest V}
    (hψ : TransTests F.symm half (backFrame F T) (backFrame F S) i j φ ψ)
    {θ : Fin r → Fin s → Fin r → Fin s → KernelTest X}
    (hθ : ∀ u l, TransTests F half T S u l (ψ u l) (θ u l)) (c : Fin r) (d : Fin s) :
    (∑ u, ∑ l, θ u l c d) = if c = i then if d = j then φ else 0 else 0 := by
  apply TestFunction.ext
  intro w
  by_cases hw : w ∈ kernelDomain X
  · let ev : KernelTest X →+ ℂ :=
      ⟨⟨fun f => f w,rfl⟩,fun _ _ => rfl⟩
    change ev _ = ev _
    simp only [map_sum,apply_ite ev,map_zero]
    let x := F.invFun w.1
    let y := F.invFun w.2
    refine Eq.trans ?_ (frameCancel (T x) (S y) (ht.2 x (F.inv_mapsTo hw.1))
      (hs.2 y (F.inv_mapsTo hw.2)) i c j d (φ w))
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro l _
    have e := congrFun (hθ u l c d) w
    rw [Set.indicator_of_mem hw] at e
    have g := congrFun (hψ u l) (x,y)
    rw [Set.indicator_of_mem (show (x,y) ∈ kernelDomain V from
      ⟨F.inv_mapsTo hw.1,F.inv_mapsTo hw.2⟩)] at g
    change ψ u l (x,y) = (backFrame F T (F.toFun (F.invFun w.1)))⁻¹ i u *
      backFrame F S (F.toFun (F.invFun w.2)) l j *
        φ (F.toFun (F.invFun w.1),F.toFun (F.invFun w.2)) *
        (oldWeight F.symm half (pairMap F.invFun w) : ℂ) at g
    rw [F.right_inv _ hw.1,F.right_inv _ hw.2] at g
    change θ u l c d w = (T x)⁻¹ u c * S y d l * ψ u l (x,y) * _ at e
    rw [g] at e
    have eq : (oldWeight F.symm half (pairMap F.invFun w) : ℂ) * oldWeight F half w = 1 := by
      rw [← Complex.ofReal_mul,backWeight F half hw,Complex.ofReal_one]
    refine e.trans ?_
    change (T x)⁻¹ u c * S y d l * ((T x)⁻¹⁻¹ i u * (S y)⁻¹ l j * φ w *
      (oldWeight F.symm half (pairMap F.invFun w) : ℂ)) * (oldWeight F half w : ℂ) = _
    simp only [mul_assoc,eq,mul_one]
  · have zero (f : KernelTest X) : f w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hw (f.tsupport_subset h))
    exact (zero _).trans (zero _).symm

lemma sumExchange {A B : Type} [Fintype A] [Fintype B] (g : A → B → A → B → ℂ) :
    (∑ i, ∑ j, ∑ c, ∑ d, g i j c d) = ∑ c, ∑ d, ∑ i, ∑ j, g i j c d := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x y : A × B) => g x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using h

lemma conjugateCancel (ht : Frames V T) (hs : Frames V S)
    (h : Conjugate half F T S K L) {M : MatrixKernel X r s}
    (g : Conjugate half F.symm (backFrame F T) (backFrame F S) L M) : M = K := by
  funext i j
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,he⟩ := g i j φ
  choose θ hθ e using fun u l => h u l (ψ u l)
  have eq := testsCancel (F := F) (half := half) ht hs (i := i) (j := j) (φ := φ)
    (ψ := ψ) hψ (θ := θ) hθ
  rw [he]
  simp only [e]
  rw [sumExchange (fun u l c d => K c d (θ u l c d))]
  have hsum (c : Fin r) (d : Fin s) :
      (∑ u, ∑ l, K c d (θ u l c d)) = if c = i then if d = j then K c d φ else 0 else 0 := by
    simp only [← map_sum,eq]
    split_ifs <;> simp
  simp only [hsum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci; simp [hci]
  · simp

theorem rapidChange_conditional (hu : ProperCalculus.Expected.uniqueSymbol)
    (hl : Change.Expected.transportLaw) (hg : Change.Expected.conjugation) :
    Expected.rapidChange := by
  intro n r s X V F T S ht hs half m K L hk hc z hx hn
  refine ⟨rapidForward hu hl ht hs hk hc hx hn,?_⟩
  have hL := ((hg F ht hs half m K hk).2 L hc).1
  have dt := framesBack F ht
  have ds := framesBack F hs
  obtain ⟨M,hM⟩ := (hg F.symm dt ds half m L hL).1
  have em := conjugateCancel ht hs hc hM
  subst M
  have e : liftChart F.symm.toFun (liftChart F.toFun z) = z := chartCancel F hx
  have hne : (liftChart F.toFun z).2 ≠ 0 := by
    intro eq
    have k := congrArg Prod.snd e
    change dualInv _ (liftChart F.toFun z).2 = z.2 at k
    rw [eq,map_zero] at k
    exact hn k.symm
  intro h
  exact rapidForward hu hl dt ds hL hM (F.mapsTo hx) hne (by rw [e]; exact h)

end Invariance


section Restriction
variable {X D W V : Opens (E n)} {K : Kernel X} {f : Sym n}

lemma restrictPsi (hd : D ≤ X) (h : IsPsi m K) : IsPsi m (restrictTo D K) := by
  obtain ⟨⟨k,hk,he⟩,hp⟩ := h
  refine ⟨⟨k,hk.mono (fun _ hw => ⟨⟨hd hw.1.1,hd hw.1.2⟩,hw.2⟩),?_⟩,?_⟩
  · intro φ hs
    rw [restrictApply hd]
    exact he _ (fun _ hw => ⟨⟨hd (hs hw).1.1,hd (hs hw).1.2⟩,(hs hw).2⟩)
  · intro x hx
    obtain ⟨W,hw,R,⟨hwx,hr⟩,a,⟨_,ha,hb⟩,hA⟩ := hp x (hd hx)
    let P := D ⊓ W
    have pd : P ≤ D := inf_le_left
    have pw : P ≤ W := inf_le_right
    refine ⟨P,⟨hx,hw⟩,restrictTo P R,⟨pd,?_⟩,a,⟨P.isOpen,
      ha.mono (Set.prod_mono pw (Set.prod_mono pw le_rfl)),
      fun A hA' hk B hB => hb A (hA'.trans pw) hk B (hB.trans pw)⟩,?_⟩
    · intro φ
      rw [restrictApply hd,restrictApply pw,← hr]
      rfl
    · intro χ hχ φ
      rw [restrictApply pw]
      exact hA χ hχ (extendKernelTest pw φ)

lemma onRestriction (hd : D ≤ X) (hw : W ≤ D) :
    HasLocalLeftSymbol W m (restrictTo D K) f ↔ HasLocalLeftSymbol W m K f := by
  constructor
  · rintro ⟨A,⟨_,he⟩,ha⟩
    refine ⟨A,⟨hw.trans hd,fun φ => ?_⟩,ha⟩
    rw [← he,restrictApply hd]
    rfl
  · rintro ⟨A,⟨_,he⟩,ha⟩
    refine ⟨A,⟨hw,fun φ => ?_⟩,ha⟩
    rw [restrictApply hd,← he]
    rfl

lemma rapidRestrict (hu : ProperCalculus.Expected.uniqueSymbol)
    (hr : Change.Expected.reduction) (h : IsPsi m K) (hd : D ≤ X) (hx : z.1 ∈ D) :
    KernelRapidAt (restrictTo D K) z ↔ KernelRapidAt K z := by
  obtain ⟨B,hb,g,hg⟩ := localSymbolExists hr h (hd hx)
  have e := shrinkLeft hg (D := D ⊓ B) inf_le_right
  have hy : z.1 ∈ (D ⊓ B : Opens _) := ⟨hx,hb⟩
  exact (representative_conditional hu ((onRestriction hd inf_le_left).mpr e) z hy).1.trans
    (representative_conditional hu e z hy).1.symm

lemma matrixCompare (hu : ProperCalculus.Expected.uniqueSymbol) {K : MatrixKernel X r r}
    (ha : ComponentSymbol V m K a) (hb : ComponentSymbol W m K b)
    (hx : z.1 ∈ V) (hy : z.1 ∈ W) (hn : z.2 ≠ 0) :
    MatrixEllipticAt V m a z ↔ MatrixEllipticAt W m b z := by
  cases r with
  | zero => exact iff_of_true (emptyRank V.isOpen _ hx hn) (emptyRank W.isOpen _ hy hn)
  | succ r =>
    exact compare (W := ((V ⊓ W : Opens _) : Set _))
      (fun i j => localOrder (ha i j)) (fun i j => localOrder (hb i j))
      (fun i j => overlapSmooth hu (ha i j) (hb i j) _) hx hy (And.intro hx hy) hn

end Restriction


section Atlas
variable {A : SmoothAtlas n} {r s : ℕ} {D : FrameBundle A s} {R : FrameBundle A r}
  {K : BundleKernel D R}

def overlapOpen (A : SmoothAtlas n) (i j : A.Index) : Opens (E n) :=
  ⟨overlap A i j,(A.chart j).continuousOn_invFun.isOpen_inter_preimage
    (A.chart j).open_target (A.chart i).open_source⟩

lemma overlapLe (A : SmoothAtlas n) (i j : A.Index) : overlapOpen A i j ≤ patch A j :=
  fun _ h => h.1

lemma transMaps (A : SmoothAtlas n) (i j : A.Index) :
    Set.MapsTo (transition A i j) (overlapOpen A i j) (overlapOpen A j i) := by
  intro t ht
  have hi : (A.chart j).symm t ∈ (A.chart i).source := ht.2
  refine ⟨(A.chart i).map_source hi,?_⟩
  change (A.chart i).symm (A.chart i ((A.chart j).symm t)) ∈ (A.chart j).source
  rw [(A.chart i).left_inv hi]
  exact (A.chart j).map_target ht.1

lemma transLeft (A : SmoothAtlas n) (i j : A.Index) (t : E n) (ht : t ∈ overlapOpen A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv (show (A.chart j).symm t ∈ (A.chart i).source from ht.2),
    (A.chart j).right_inv ht.1]

def atlasChange (A : SmoothAtlas n) (i j : A.Index) :
    SmoothChart (overlapOpen A j i) (overlapOpen A i j) where
  toFun := transition A i j
  invFun := transition A j i
  mapsTo := transMaps A i j
  inv_mapsTo := transMaps A j i
  left_inv := transLeft A i j
  right_inv := transLeft A j i
  smooth := A.smooth i j
  inv_smooth := A.smooth j i

lemma overlapMem {x : A.Base} {i j : A.Index} (hi : x ∈ (A.chart i).source)
    (hj : x ∈ (A.chart j).source) : A.chart j x ∈ overlapOpen A i j :=
  ⟨(A.chart j).map_source hj,by
    change (A.chart j).symm (A.chart j x) ∈ (A.chart i).source
    rwa [(A.chart j).left_inv hj]⟩

def localPoint (z : PuncturedCotangent A) (i : A.Index) (hi : z.val.1 ∈ (A.chart i).source) :
    Base n := (A.chart i z.val.1,z.val.2.coord i hi)

lemma atlasLift (z : PuncturedCotangent A) {i j : A.Index} (hi : z.val.1 ∈ (A.chart i).source)
    (hj : z.val.1 ∈ (A.chart j).source) :
    liftChart (atlasChange A i j).toFun (localPoint z j hj) = localPoint z i hi := by
  unfold liftChart localPoint
  rw [dualFormula (atlasChange A i j) (overlapMem hi hj)]
  apply Prod.ext
  · change A.chart i ((A.chart j).symm (A.chart j z.val.1)) = _
    rw [(A.chart j).left_inv hj]
  · exact (z.val.2.glue i j hi hj).symm

lemma frameLeft (R : FrameBundle A r) {i j : A.Index} {t : E n} (ht : t ∈ overlapOpen A i j) :
    R.S j i (transition A i j t) * R.S i j t = 1 :=
  (R.cocycle j i j t ht ⟨ht.1,(A.chart j).map_target ht.1⟩).trans (R.unit j _ ht.1)

lemma frameValid (R : FrameBundle A r) (i j : A.Index) : Frames (overlapOpen A i j) (R.S i j) := by
  refine ⟨R.smooth i j,fun t ht => ?_⟩
  have e := congrArg Matrix.det (frameLeft R ht)
  rw [Matrix.det_mul,Matrix.det_one] at e
  exact right_ne_zero_of_mul (ne_zero_of_eq_one e)

lemma frameInverse (R : FrameBundle A r) {i j : A.Index} {t : E n} (ht : t ∈ overlapOpen A j i) :
    (R.S i j (transition A j i t))⁻¹ = R.S j i t := by
  have e := frameLeft R (transMaps A j i ht)
  rw [transLeft A j i _ ht] at e
  have u := isUnit_iff_ne_zero.mpr ((frameValid R i j).2 _ (transMaps A j i ht))
  exact (one_mul _).symm.trans (by rw [← e,Matrix.mul_nonsing_inv_cancel_right _ _ u])

def overlapKernel (K : BundleKernel D R) (i j : A.Index) :
    MatrixKernel (overlapOpen A j i) r s :=
  fun c d => restrictTo (overlapOpen A j i) (diagonalKernel K i c d)

lemma overlapPsi (h : IsBundlePsi m K) (i j : A.Index) :
    EntrywiseKernel (IsPsi m) (overlapKernel K i j) :=
  fun c d => restrictPsi (overlapLe A j i) (h.2 i c d)


lemma atlasConjugate (K : BundleKernel D R) (i j : A.Index) :
    Conjugate false (atlasChange A i j) (R.S i j) (D.S i j)
      (overlapKernel K i j) (overlapKernel K j i) := by
  intro a b φ
  let F := atlasChange A i j
  obtain ⟨ψ,he,hk⟩ := K.glue j j i i a b (extendKernelTest (overlapLe A i j) φ) φ.tsupport_subset
  have hs (c d) : tsupport (ψ c d) ⊆ kernelDomain (overlapOpen A j i) := by
    have h : tsupport (ψ c d) ⊆ pairMap F.toFun '' tsupport φ := by
      apply closure_minimal _
        (φ.hasCompactSupport.image_of_continuousOn ((pairCont F).mono φ.tsupport_subset)).isClosed
      intro x hx
      change ψ c d x ≠ 0 at hx
      rw [he c d] at hx
      have hu : x ∈ overlap A j i ×ˢ overlap A j i := by
        by_contra hn
        exact hx (Set.indicator_of_notMem hn _)
      rw [Set.indicator_of_mem hu] at hx
      refine ⟨pairMap F.invFun x,subset_tsupport φ ?_,Prod.ext
        (F.right_inv _ hu.1) (F.right_inv _ hu.2)⟩
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    exact h.trans (Set.image_subset_iff.mpr fun _ hw => pairMaps F (φ.tsupport_subset hw))
  refine ⟨fun c d => narrowTest (ψ c d) (hs c d),?_,?_⟩
  · intro c d
    change ⇑(ψ c d) = _
    rw [he c d]
    apply Set.indicator_congr
    intro w hw
    have e := frameInverse R (i := i) (j := j) (t := w.1) hw.1
    dsimp only
    rw [← e]
    rfl
  · unfold overlapKernel
    rw [restrictApply (overlapLe A i j)]
    refine hk.trans ?_
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [restrictApply (overlapLe A j i)]
    rfl

lemma bundleRapid (hu : ProperCalculus.Expected.uniqueSymbol)
    (hl : Change.Expected.transportLaw) (h : IsBundlePsi m K) (z : PuncturedCotangent A)
    (j : A.Index) (hj : z.val.1 ∈ (A.chart j).source) :
    BundleRapidAt K z ↔ ∀ c d, KernelRapidAt (diagonalKernel K j c d) (localPoint z j hj) := by
  refine ⟨?_,fun e => ⟨j,hj,e⟩⟩
  rintro ⟨i,hi,hr⟩
  have h₁ : ∀ c d, KernelRapidAt (overlapKernel K i j c d)
      (liftChart (atlasChange A i j).toFun (localPoint z j hj)) := by
    rw [atlasLift z hi hj]
    intro c d
    exact (rapidRestrict hu hl.2.2.2 (h.2 i c d) (overlapLe A j i)
      (z := localPoint z i hi) (overlapMem hj hi)).mpr (hr c d)
  have h₂ := rapidForward hu hl (frameValid R i j) (frameValid D i j)
    (overlapPsi h i j) (atlasConjugate K i j) (z := localPoint z j hj)
    (overlapMem hi hj) (z.property j hj) h₁
  intro c d
  exact (rapidRestrict hu hl.2.2.2 (h.2 j c d) (overlapLe A i j)
    (z := localPoint z j hj) (overlapMem hi hj)).mp (h₂ c d)

end Atlas

section LocalEllipticity
variable {X V W P : Opens (E n)} {F : SmoothChart X V}
  {T S : E n → Mat r r} {K : MatrixKernel X r r} {L : MatrixKernel V r r}

lemma transportElliptic (hg : Change.Expected.conjugation) (ht : Frames V T) (hs : Frames V S)
    (hk : EntrywiseKernel (IsPsi m) K) (hc : Conjugate false F T S K L)
    (ha : ComponentSymbol W m K a) (hx : z.1 ∈ V) (hz : z.2 ≠ 0)
    (he : MatrixEllipticAt W m a (liftChart F.toFun z)) :
    ∃ (P : Opens (E n)) (b : Base n → Mat r r), z.1 ∈ P ∧ P ≤ V ∧ ComponentSymbol P m L b ∧
      MatrixEllipticAt P m b z := by
  obtain ⟨_,G,⟨ho,hzG⟩,_⟩ := id he
  obtain ⟨hw,hn,_⟩ := ho.2 _ hzG
  obtain ⟨P,b,hp,pv,_,hb,hl⟩ := ((hg F ht hs false m K hk).2 L hc).2.2.2 _ hx W a hw ha
  refine ⟨P,b,hp,pv,hb,?_⟩
  cases r with
  | zero => exact emptyRank P.isOpen _ hp hz
  | succ r =>
    have h1 := (rayElliptic he.1 hw hn).mp he
    have h2 := chartBound (a := a) (m := m) F hx hz hn h1
    have h3 := (frameRay ht hs hx).mp h2
    have h4 : EntrywiseSym (IsSymbol P m) b := fun i j => (hl i j).1
    apply (rayElliptic h4 hp hz).mpr
    exact (rayCompare (W := P) (m := m) (a := fun w =>
      (T w.1)⁻¹ * a (liftChart F.toFun w) * S w.1) (b := b)
        (fun i j => (hl i j).2) hp hz).mp h3

lemma shrinkElliptic (he : MatrixEllipticAt W m a z) (hp : z.1 ∈ P) (hw : P ≤ W) :
    MatrixEllipticAt P m a z := by
  obtain ⟨ha,G,⟨⟨ho,hg⟩,hz⟩,c,R,hc,hR,hb⟩ := he
  refine ⟨?_,G ∩ ((P : Set _) ×ˢ Set.univ),
    ⟨⟨ho.inter (P.isOpen.prod isOpen_univ),?_⟩,hz,hp,trivial⟩,
    c,R,hc,hR,fun w hy => hb w hy.1⟩
  · intro i j
    exact ⟨P.isOpen,(ha i j).2.1.mono (Set.prod_mono hw le_rfl),
      fun B hs => (ha i j).2.2 B (hs.trans hw)⟩
  · intro w hy
    exact ⟨hy.2.1,(hg w hy.1).2.1,fun t ht => ⟨(hg w hy.1).2.2 t ht,hy.2.1,trivial⟩⟩

end LocalEllipticity


theorem bundle_conditional (hu : ProperCalculus.Expected.uniqueSymbol)
    (hl : Change.Expected.transportLaw) (hg : Change.Expected.conjugation) : Expected.bundle := by
  refine ⟨fun h z i hi => bundleRapid hu hl h z i hi,?_⟩
  intro n r A D R m K hk z j hj V b hx hv hb
  refine ⟨?_,fun he => ⟨j,hj,V,b,hv,hb,he⟩⟩
  rintro ⟨i,hi,W,a,_,ha,he⟩
  let x := localPoint z i hi
  let y := localPoint z j hj
  let B := overlapOpen A j i
  let C := overlapOpen A i j
  have xi : x.1 ∈ B := overlapMem hj hi
  have yj : y.1 ∈ C := overlapMem hi hj
  have xw : x.1 ∈ W := by
    obtain ⟨_,G,⟨ho,hz⟩,_⟩ := he
    exact (ho.2 _ hz).1
  have hw : ComponentSymbol (B ⊓ W) m (overlapKernel K i j) a := fun c d =>
    (onRestriction (overlapLe A j i) inf_le_left).mpr (shrinkLeft (ha c d) inf_le_right)
  have h₁ : MatrixEllipticAt (B ⊓ W : Opens _) m a (liftChart (atlasChange A i j).toFun y) := by
    rw [atlasLift z hi hj]
    exact shrinkElliptic he (And.intro xi xw) inf_le_right
  obtain ⟨P,g,hy,hp,hg',heg⟩ :=
    transportElliptic hg (frameValid R i j) (frameValid D i j) (overlapPsi hk i j)
      (atlasConjugate K i j) hw (z := y) yj (z.property j hj) h₁
  have h₂ : ComponentSymbol P m (diagonalKernel K j) g :=
    fun c d => (onRestriction (overlapLe A i j) hp).mp (hg' c d)
  exact (matrixCompare hu h₂ hb (z := y) hy hx (z.property j hj)).mp heg



/-- Recover membership of the perturbed symbol from the error estimate alone. -/
lemma symbolOfLowerDifference {f g : Sym n} (hf : IsSymbol U m f)
    (he : IsSymbol U (m-1) (f-g)) : IsSymbol U m g := by
  have de := hf.2.1.sub he.2.1
  change ContDiffOn ℝ ∞ (f - (f-g)) (U ×ˢ Set.univ) at de
  rw [sub_sub_cancel] at de
  refine ⟨hf.1,de,fun K hK hk α β => ?_⟩
  obtain ⟨C,hc,hb⟩ := hf.2.2 K hK hk α β
  obtain ⟨B,hB,hb'⟩ := he.2.2 K hK hk α β
  refine ⟨C+B,add_nonneg hc hB,fun x hx ξ => ?_⟩
  have e : mixed α β (f-(f-g)) (x,ξ) =
      mixed α β f (x,ξ) - mixed α β (f-g) (x,ξ) :=
    partialSub (hf.1.prod isOpen_univ) hf.2.1 he.2.1 _ ⟨hK hx,trivial⟩
  rw [sub_sub_cancel] at e
  rw [e,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hb x hx ξ) ((hb' x hx ξ).trans ?_))
  apply mul_le_mul_of_nonneg_left _ hB
  exact Real.rpow_le_rpow_of_exponent_le (by unfold rho; apply Real.le_sqrt_of_sq_le; nlinarith)
    (sub_le_sub (sub_le_self m zero_le_one) le_rfl)

lemma ellipticOfLowerDifference (ha : EntrywiseSym (IsSymbol U m) a)
    (he : EntrywiseSym (IsSymbol U (m-1)) (a-b)) :
    MatrixEllipticAt U m a z ↔ MatrixEllipticAt U m b z :=
  perturbation_conditional ha (fun i j => symbolOfLowerDifference (ha i j) (he i j)) he z

lemma kernelPrincipal (hu : ProperCalculus.Expected.uniqueSymbol) {X : Opens (E n)}
    {K : Kernel X} {c : ℂ} (h : PrincipalAt K m z.1 z.2 c) (hn : z.2 ≠ 0) :
    KernelEllipticAt m K z ↔ c ≠ 0 := by
  obtain ⟨W,f,g,hx,hf,hg,rfl⟩ := h
  exact (representative_conditional hu hf z hx).2.trans (scalarPrincipal_conditional hg z hx hn)

end JointExpansions.AN19.Conic

noncomputable def _root_.«JointExpansions».«AN19».«Conic».«Local».«RapidAt» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«RapidAtType» :=
  @_root_.«JointExpansions».«AN19».«Conic».«Local».«RapidAt_conditional»
noncomputable def _root_.«JointExpansions».«AN19».«Conic».«Local».«liftChart» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«liftChartType» :=
  @_root_.«JointExpansions».«AN19».«Conic».«Local».«liftChart_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«bundle» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«bundle» :=
  @_root_.«JointExpansions».«AN19».«Conic».«bundle_conditional» (@_root_.«JointExpansions».«AN19».«ProperCalculus».«uniqueSymbol») (@_root_.«JointExpansions».«AN19».«Change».«transportLaw») (@_root_.«JointExpansions».«AN19».«Change».«conjugation»)
theorem _root_.«JointExpansions».«AN19».«Conic».«ellipticChange» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«ellipticChange» :=
  @_root_.«JointExpansions».«AN19».«Conic».«ellipticChange_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«expansion» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«expansion» :=
  @_root_.«JointExpansions».«AN19».«Conic».«expansion_conditional» (@_root_.«JointExpansions».«AN19».«Change».«transportLaw»)
theorem _root_.«JointExpansions».«AN19».«Conic».«inverseBounds» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«inverseBounds» :=
  @_root_.«JointExpansions».«AN19».«Conic».«inverseBounds_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«perturbation» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«perturbation» :=
  @_root_.«JointExpansions».«AN19».«Conic».«perturbation_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«principal» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«principal» :=
  @_root_.«JointExpansions».«AN19».«Conic».«principal_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«rapidChange» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«rapidChange» :=
  @_root_.«JointExpansions».«AN19».«Conic».«rapidChange_conditional» (@_root_.«JointExpansions».«AN19».«ProperCalculus».«uniqueSymbol») (@_root_.«JointExpansions».«AN19».«Change».«transportLaw») (@_root_.«JointExpansions».«AN19».«Change».«conjugation»)
theorem _root_.«JointExpansions».«AN19».«Conic».«rapidOpen» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«rapidOpen» :=
  @_root_.«JointExpansions».«AN19».«Conic».«rapidOpen_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«representative» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«representative» :=
  @_root_.«JointExpansions».«AN19».«Conic».«representative_conditional» (@_root_.«JointExpansions».«AN19».«ProperCalculus».«uniqueSymbol»)
theorem _root_.«JointExpansions».«AN19».«Conic».«scalar» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«scalar» :=
  @_root_.«JointExpansions».«AN19».«Conic».«scalar_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«scalarPrincipal» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«scalarPrincipal» :=
  @_root_.«JointExpansions».«AN19».«Conic».«scalarPrincipal_conditional»
theorem _root_.«JointExpansions».«AN19».«Conic».«smoothEmpty» : _root_.«JointExpansions».«AN19».«Conic».«Expected».«smoothEmpty» :=
  @_root_.«JointExpansions».«AN19».«Conic».«smoothEmpty_conditional»
