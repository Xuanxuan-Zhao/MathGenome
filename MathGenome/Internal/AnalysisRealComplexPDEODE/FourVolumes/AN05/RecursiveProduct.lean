import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RecursiveProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoefficientMass
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Currents
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open TopologicalSpace Filter MeasureTheory Finset
open scoped ContDiff Topology ComplexConjugate
namespace FourVolumes.AN05.Recursive
open FormCalculus StrongCone CoefficientMass
variable {n p m : ℕ} {Ω V : Opens (Cn n)} {T S M : Current Ω} {u : Cn n → ℝ}

abbrev productGraph := @RecursiveProduct

lemma compactSupport (φ : TestForm Ω) : IsCompact (testSupport φ) :=
  isCompact_iUnion fun I => isCompact_iUnion fun J => (φ I J).hasCompactSupport

lemma supportSub (φ : TestForm Ω) : testSupport φ ⊆ (Ω : Set _) :=
  Set.iUnion_subset fun I => Set.iUnion_subset fun J => (φ I J).tsupport_subset

lemma outside {φ : TestForm Ω} {z : Cn n} (hz : z ∉ testSupport φ) (I J) :
    φ I J z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (Set.mem_iUnion.mpr
    ⟨I, Set.mem_iUnion.mpr ⟨J,h⟩⟩))

lemma borel (h : BoundedPSH Ω u) : LocallyBoundedBorel Ω (fun z => ↑(u z)) := by
  constructor
  · have e := (upperSemicontinuousOn_iff_restrict.mpr h.1.2.1.1).measurable.ereal_toReal
    simp only [Set.domRestrict_apply] at e
    exact Complex.continuous_ofReal.measurable.comp e
  intro K hk hs
  obtain ⟨C,hC⟩ := h.2 K hk hs
  exact ⟨C,fun z hz => by simpa using hC z hz⟩

lemma radialKernel (n : ℕ) : ∃ ρ : Cn n → ℝ, IsRadialMollifier ρ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let f : Cn n → ℝ := fun z => b (∑ j, ‖z j‖ ^ 2)
  have hf : ContDiff ℝ ∞ f := by
    apply b.contDiff.comp
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℂ) i).norm_sq ℂ
  have eq (z : Cn n) : f z = b (euclideanLength z ^ 2) := by
    rw [euclideanLength, Real.sq_sqrt (by positivity)]
  have hs : Function.support f ⊆ euclideanBall 0 1 := by
    intro z hz
    have he : euclideanLength z ^ 2 ∈ Function.support ⇑b := by
      rwa [Function.mem_support,← eq]
    rw [b.support_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg _)] at he
    change euclideanLength (_ - 0) < 1
    rw [sub_zero]
    change _ < (1 : ℝ) at he
    nlinarith
  have hc : HasCompactSupport f := (Radial.compact 0 (show (0:ℝ) ≤ 1 by norm_num)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x h => (show euclideanLength (x - 0) < 1 from hs h).le)
      (Radial.compact 0 (show (0:ℝ) ≤ 1 by norm_num)).isClosed)
  have h0 : f 0 ≠ 0 := by simp [f,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  have hp : 0 < ∫ z, f z ∂lebesgueVolume n :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      hc (fun _ => b.nonneg) h0
  let c := ∫ z, f z ∂lebesgueVolume n
  refine ⟨fun z => f z / c,hf.div_const _,fun z => div_nonneg b.nonneg hp.le,
    fun z w h => by dsimp only; rw [eq,h,← eq],fun z hz => hs (fun e => hz (by dsimp only; rw [e,zero_div])),?_⟩
  rw [integral_div,div_self hp.ne']

lemma extension {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ (Ω : Set _))
    (hu : ContDiffOn ℝ ∞ u Ω) :
    ∃ g : Cn n → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ K, g =ᶠ[𝓝 z] u := by
  obtain ⟨L,hL,hi,hs'⟩ := exists_compact_between hk Ω.isOpen hs
  have e : ContDiffOn ℝ ∞ (fun z => (u z : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  obtain ⟨g,hg,he⟩ := extendCompact e ⟨L,hL⟩ hs'
  refine ⟨fun z => (g z).re,Complex.reCLM.contDiff.comp hg,fun z hz => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hi hz)] with x hx
  exact congrArg Complex.re (he hx)

open Regularization in
lemma approx {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ (Ω : Set _))
    (hu : BoundedPSH Ω u) :
    ∃ g, ApproxOn K u g ∧ ∀ k z, z ∈ K → ∀ v,
      (leviForm (g k) z v).im = 0 ∧ 0 ≤ (leviForm (g k) z v).re := by
  obtain ⟨ρ,hρ⟩ := radialKernel n
  let U := fun z => (u z : EReal)
  have hn : ∀ x ∈ Ω, ∃ a ∈ connectedComponentIn (Ω : Set _) x, U a ≠ ⊥ :=
    fun x hx => ⟨x,mem_connectedComponentIn hx,EReal.coe_ne_bot _⟩
  obtain ⟨d,hd,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hl : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall hpos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (small Ω.isOpen hk hs))
  let e := fun k : ℕ => d (k+N)
  have he (k) : 0 < e k := hpos _
  have hK (k) : K ⊆ smoothingRegion (Ω : Set _) (e k) := hN _ (by omega)
  let f := fun k => conv U ρ (e k)
  let V := fun k => (⟨smoothingRegion (Ω : Set _) (e k),region_open Ω.isOpen (he k)⟩ :
    Opens (Cn n))
  have hf (k) : ContDiffOn ℝ ∞ (f k) (V k) ∧
      IsPlurisubharmonicOn (V k) (fun z => ↑(f k z)) := psh hu.1 hn hρ (he k)
  choose g hg heq0 using fun k => extension (Ω := V k) hk (hK k) (hf k).1
  have heq (k) (z) (hz : z ∈ K) : g k =ᶠ[𝓝 z] f k := heq0 k z hz
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn ((hf 0).1.continuousOn.mono (hK 0))
  refine ⟨g,⟨hg,⟨max C D,fun k z hz => ?_⟩,fun z hz => ?_⟩,fun k z hz v => ?_⟩
  · rw [(heq k z hz).eq_of_nhds,abs_le]
    have lo : u z ≤ f k z := EReal.coe_le_coe_iff.mp
      (compare hu.1 hn hρ (he k) (region_ball (hK k hz))).1
    have hi : f k z ≤ f 0 z := (compare hu.1 hn hρ (he 0) (region_ball (hK 0 hz))).2
      _ (he k) (hd.antitone (by omega))
    exact ⟨(neg_le_neg (le_max_left C D)).trans ((abs_le.mp (hC z hz)).1.trans lo),
      hi.trans ((le_abs_self _).trans ((hD z hz).trans (le_max_right C D)))⟩
  · have ht : Tendsto e atTop (𝓝[>] 0) := hl.comp (tendsto_add_atTop_nat N)
    have ht' : Tendsto (fun k => (f k z : EReal)) atTop (𝓝 (u z : EReal)) :=
      ((regularization hu.1 hn).2 hρ |>.2.1 z (hs hz)).2.comp ht
    simp_rw [fun k => (heq k z hz).eq_of_nhds]
    simpa [Function.comp_def] using
      (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp ht'
  · have eq : leviForm (g k) z v = leviForm (f k) z v := by
      unfold leviForm
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      have h : partialZBar l (fun w => (g k w : ℂ)) =ᶠ[𝓝 z]
          partialZBar l (fun w => (f k w : ℂ)) := by
        filter_upwards [(heq k z hz).eventuallyEq_nhds] with x hx
        have h' : (fun w => (g k w : ℂ)) =ᶠ[𝓝 x] (fun w => (f k w : ℂ)) :=
          hx.fun_comp Complex.ofReal
        simp only [partialZBar,partialX,partialY,h'.lineDeriv_eq]
      simp only [partialZ,partialX,partialY,h.lineDeriv_eq]
    rw [eq]
    exact (smoothLevi (V k).isOpen ((hf k).1.of_le (by simp))).mp (hf k).2 z (hK k hz) v

lemma scale_apply (g : Cn n → ℝ) (hg : ContDiff ℝ ∞ g) (φ : TestForm Ω) (I J z) :
    scaleTest g hg φ I J z = (g z : ℂ) * φ I J z := mul_comm _ _

lemma potential (hT : PositiveCurrent p T) (hu : BoundedPSH Ω u) :
    ∃ M, PotentialProduct u T M := by
  choose ν hν h using wordMeasure hT
  have hb := borel hu
  refine ⟨product p ν (fun z => ↑(u z)),⟨hb,measures (p := p) ν,represents hT hν h,?_⟩,?_⟩
  · intro U φ hs
    rw [productEval hν hb]
    exact expansionWedge hν U φ _ (fun I J a => borelInt (hν a) hb _) hs
  intro φ g hg
  obtain ⟨C,hC⟩ := hg.2.1
  rw [productEval hν hb]
  simp_rw [expansionTest hT h,expansion]
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
  apply tendsto_integral_of_dominated_convergence (fun z => C * ‖φ I J z‖)
  · exact fun k => (scaleTest _ (hg.1 k) φ I J).continuous.aestronglyMeasurable
  · exact (testIntegrable (hν a) (φ I J)).norm.const_mul _
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [scale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hz : z ∈ testSupport φ
    · exact mul_le_mul_of_nonneg_right (hC k z hz) (norm_nonneg _)
    simp [outside hz I J]
  refine Eventually.of_forall fun z => ?_
  simp_rw [scale_apply]
  by_cases hz : z ∈ testSupport φ
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.2.2 z hz)).mul
      tendsto_const_nhds
  simp [outside hz I J]

lemma potentialUnique (hu : BoundedPSH Ω u) (h : PotentialProduct u T S)
    (h' : PotentialProduct u T M) : S = M := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨g,hg,-⟩ := approx (compactSupport φ) (supportSub φ) hu
  exact tendsto_nhds_unique (h.2 φ g hg) (h'.2 φ g hg)

open FormCalculus.localRep
lemma splitD (φ : TestForm Ω) : testD φ = testDel φ + testDelBar φ := by
  unfold testD testDel testDelBar formDerivative
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => splitTerm i (fun I J => testX i (φ I J))
    (fun I J => testY i (φ I J))

lemma delP (φ : TestForm Ω) : testDel φ = P Ω φ := by
  rw [testDel,formDerivative,P,exterior_apply]
  apply sum_congr rfl
  intro i _
  change wedgeLinear (dz i) (fun I J => testZ i (φ I J)) = _
  congr 1
  funext I J
  change (2 : ℂ)⁻¹ • (testX i (φ I J) - Complex.I • testY i (φ I J)) =
    (2 : ℂ)⁻¹ • (testX i (φ I J) + (-Complex.I) • testY i (φ I J))
  rw [neg_smul,sub_eq_add_neg]

lemma barB' (φ : TestForm Ω) : testDelBar φ = B Ω φ := by
  rw [localRep.B,exterior_apply]; rfl

abbrev dd (φ : TestForm Ω) := testD (testDc φ)

lemma ddDC (φ : TestForm Ω) : dd φ = D Ω (C Ω φ) := by
  simp only [dd,splitD,testDc,delP,barB']; rfl

lemma identities (φ : TestForm Ω) :
    D Ω (D Ω φ) = 0 ∧ D Ω (C Ω φ) = Complex.I • P Ω (B Ω φ) ∧
    C Ω (D Ω φ) = -(D Ω (C Ω φ)) := by
  have h := complexIdentities testLine (fun v w x => test_comm w v x) φ
  exact ⟨h.1,h.2.2.2.2⟩

lemma ddClosed (h : ∀ φ, S φ = currentDDcAction M φ) : ClosedCurrent S := by
  intro φ
  rw [h]
  change M (dd _) = 0
  rw [ddDC,delP,barB']
  change M (D Ω (C Ω (D Ω φ))) = 0
  rw [(identities φ).2.2,map_neg,(identities _).1,neg_zero,map_zero]

lemma ddNatural {φ : TestForm V} {ψ : TestForm Ω} (h : ∀ z, testAt ψ z = testAt φ z) :
    ∀ z, testAt (dd ψ) z = testAt (dd φ) z := by
  have h₁ : localRep ⊤ (realize ψ) ψ := fun _ _ _ _ => rfl
  have h₂ : localRep ⊤ (realize ψ) φ := fun I J z _ => congrFun (congrFun (h z) I) J
  intro z
  rw [ddDC,ddDC]
  funext I J
  exact (h₁.dc.d I J (show z ∈ (⊤ : Opens (Cn n)) from trivial)).symm.trans
    (h₂.dc.d I J trivial)

lemma potLocal {R Q : Current V} {v : Cn n → ℝ}
    (hv : BoundedPSH V v) (he : Set.EqOn u v V) (hT : RestrictsCurrent T R)
    (h : PotentialProduct u T M) (h' : PotentialProduct v R Q) : RestrictsCurrent M Q := by
  intro φ ψ e
  have es : testSupport ψ = testSupport φ := by
    unfold testSupport
    exact congrArg (fun f : FunctionForm n => ⋃ I, ⋃ J, tsupport (f I J))
      (show realize ψ = realize φ by
        funext I J z; exact congrFun (congrFun (e z) I) J)
  obtain ⟨g,hg,-⟩ := approx (compactSupport φ) (supportSub φ) hv
  have hg' : ApproxOn (testSupport ψ) u g := by
    rw [es]
    exact ⟨hg.1,hg.2.1,fun z hz => by rw [he (supportSub φ hz)]; exact hg.2.2 z hz⟩
  refine tendsto_nhds_unique (h'.2 φ g hg) ((h.2 ψ g hg').congr ?_)
  intro k
  symm
  apply hT
  intro z
  funext I J
  simp only [testAt,scale_apply]
  rw [show ψ I J z = φ I J z from congrFun (congrFun (e z) I) J]

theorem recursiveLocal : AN05.Expected.recursiveLocal := by
  intro n hn Ω V hV p T R ht hc hr hd e us vs _ _ hv h
  induction h with
  | nil =>
    intro S Q hS hQ
    change S = T at hS
    change Q = R at hQ
    rwa [hS,hQ]
  | @cons u v us vs he _ ih =>
    intro S Q hS hQ
    rw [RecursiveProduct] at hS hQ
    obtain ⟨A,M,hA,hm,hs⟩ := hS
    obtain ⟨B,N,hB,hN,hq⟩ := hQ
    have hi := ih (by simp_all only [List.length_cons]; omega)
      (fun x hx => by solve_by_elim [List.mem_cons_of_mem])
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) A B hA hB
    intro φ ψ eq
    rw [hs,hq]
    exact potLocal (hv v (by simp)) he hi hm hN _ _ (ddNatural eq)

abbrev act (a : FunctionForm n) (φ : TestForm Ω) := W (testAction Ω) a φ
lemma actAt {a : FunctionForm n} (ha : SmoothFormOn Ω a) (φ : TestForm Ω) (z : Cn n) :
    testAt (act a φ) z = formWedge (formAt a z) (testAt φ z) := by
  let L : SmoothTest Ω ℂ →ₗ[ℂ] ℂ := {
    toFun := fun f => f z
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have e (I J) (f : SmoothTest Ω ℂ) : L (testAction Ω (a I J) f) = a I J z * f z :=
    mult_apply (ha I J) f z
  funext I J
  change L (act a φ I J) = _
  simp only [act,W,wedgeWith,map_sum,map_smul,e,formWedge,formAt,testAt]

lemma actZero {a : FunctionForm n} (ha : SmoothFormOn Ω a)
    (h : ∀ z ∈ Ω, formAt a z = 0) (φ : TestForm Ω) : act a φ = 0 := by
  funext I J
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ Ω
  · have he := actAt ha φ z
    rw [h z hz,show formWedge 0 (testAt φ z) = 0 from
      show w 0 (testAt φ z) = 0 by rw [map_zero];rfl] at he
    exact congrFun (congrFun he I) J
  exact outside (mt (@supportSub _ _ (act a φ) z) hz) I J

lemma smoothZ {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin n) :
    ContDiffOn ℝ ∞ (partialZ i f) Ω ∧ ContDiffOn ℝ ∞ (partialZBar i f) Ω := by
  have hx : ContDiffOn ℝ ∞ (partialX i f) Ω := line_smooth hf _
  have hy : ContDiffOn ℝ ∞ (partialY i f) Ω := line_smooth hf _
  exact ⟨(hx.sub (contDiffOn_const.mul hy)).div_const _,(hx.add
    (contDiffOn_const.mul hy)).div_const _⟩

lemma sumSmooth {ι : Type} {s : Finset ι} {f : ι → Cn n → ℂ}
    (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) Ω) : ContDiffOn ℝ ∞ (∑ i ∈ s, f i) Ω :=
  (smoothSpace Ω).sum_mem h

lemma smoothDeriv {a : FunctionForm n} (ha : SmoothFormOn Ω a) :
    SmoothFormOn Ω (formDel a) ∧ SmoothFormOn Ω (formDelBar a) := by
  constructor <;> intro I J <;>
    simp only [formDel,formDelBar,formDerivative,leftWedge,wedgeWith,Finset.sum_apply] <;>
    apply sumSmooth <;> intro i _ <;> apply sumSmooth <;> intro K _ <;>
    apply sumSmooth <;> intro L _ <;> apply contDiffOn_const.smul <;>
    apply contDiffOn_const.smul
  · exact (smoothZ (ha _ _) _).1
  · exact (smoothZ (ha _ _) _).2

def scalar (f : Cn n → ℂ) : FunctionForm n :=
  fun I J => if I = ∅ ∧ J = ∅ then f else 0

lemma scalarFacts {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) :
    SmoothFormOn Ω (scalar f) ∧ HasBidegree 0 0 (scalar f) := by
  constructor
  · intro I J
    unfold scalar
    split
    · exact hf
    exact contDiffOn_const
  intro I J h
  simp [scalar] at h
  simp [h]

lemma actScalar (f : Cn n → ℂ) (φ : TestForm Ω) (I J) :
    act (scalar f) φ I J = testAction Ω f (φ I J) := by
  unfold act W wedgeWith
  rw [sum_eq_single ∅,sum_eq_single ∅]
  · simp [scalar,formInversions]
  · intro L _ hL; simp [scalar,hL]
  · simp
  · intro K _ hK; simp [scalar,hK]
  · simp

lemma barScalar (f : Cn n → ℂ) :
    formDelBar (scalar f) = ∑ k, leftWedge (dzBar k) (scalar (partialZBar k f)) := by
  unfold formDelBar formDerivative
  apply sum_congr rfl
  intro k _
  congr 1
  funext I J
  unfold scalar
  split
  · rfl
  funext z
  simp [partialZBar,partialX,partialY,lineDeriv]

lemma barDegree (f : Cn n → ℂ) : HasBidegree 0 1 (formDelBar (scalar f)) := by
  intro I J h
  rw [barScalar,Finset.sum_apply,Finset.sum_apply] at h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [createBar] at hk
  split at hk
  next h =>
    by_cases e : I = ∅ ∧ J.erase k = ∅
    · rw [e.1,← insert_erase h,e.2]; simp
    simp [scalar,e] at hk
  contradiction

lemma barEntry (f : Cn n → ℂ) (I J : Finset (Fin n)) :
    formDelBar (scalar f) I J =
    ∑ k, if I = ∅ ∧ J = {k} then partialZBar k f else 0 := by
  rw [barScalar,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [createBar]
  by_cases e : I = ∅ ∧ J = {k}
  · simp [e.1,e.2,scalar,rankSign,Finset.filter_singleton]
  rw [ite_eq_right e]
  split
  next hk =>
    have he : ¬ (I = ∅ ∧ J.erase k = ∅) := by
      rintro ⟨hi,hj⟩
      exact e ⟨hi,by rw [← insert_erase hk,hj];rfl⟩
    simp [scalar,he]
  rfl

lemma hessEq (u : Cn n → ℝ) (z : Cn n) :
    formAt (hessianForm u) z = Complex.I • formAt
      (formDel (formDelBar (scalar (fun x => ↑(u x))))) z := by
  let f := fun x => (u x : ℂ)
  have aux (j : Fin n) : (fun I J => partialZ j (formDelBar (scalar f) I J) z) =
      ∑ k, partialZ j (partialZBar k f) z • dzBar k := by
    funext I J
    simp only [barEntry,Finset.sum_apply,Pi.smul_apply,dzBar,basisForm,smul_eq_mul,
      mul_ite,mul_one,mul_zero]
    by_cases h : ∃ k, I = ∅ ∧ J = {k}
    · obtain ⟨k,rfl,rfl⟩ := h
      simp
    push Not at h
    have hn (k : Fin n) : ¬ (I = ∅ ∧ J = {k}) := fun e => h k e.1 e.2
    simp [hn,partialZ,partialX,partialY,lineDeriv,Pi.zero_def]
  have ee : formAt (formDel (formDelBar (scalar f))) z =
      ∑ j, w (dz j) (fun I J => partialZ j (formDelBar (scalar f) I J) z) := by
    funext I J
    simp only [formAt,formDel,formDerivative,Finset.sum_apply,leftWedge,wedgeWith,
      Pi.smul_apply,smul_eq_mul]
    rfl
  change (∑ j, ∑ k, (Complex.I * partialZ j (partialZBar k f) z) • w (dz j) (dzBar k)) =
    Complex.I • formAt (formDel (formDelBar (scalar f))) z
  rw [ee]
  simp only [aux,map_sum,map_smul,smul_sum,smul_smul]

lemma parts (hT : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hu : ContDiffOn ℝ ∞ u Ω) (φ : TestForm Ω) :
    T (act (scalar (fun x => ↑(u x))) (dd φ)) =
      T (Complex.I • act (formDel (formDelBar (scalar (fun x => ↑(u x))))) φ) := by
  let f := fun x => (u x : ℂ)
  obtain ⟨hf,hd⟩ := scalarFacts (Ω := Ω) (f := f) (Complex.ofRealCLM.contDiff.comp_contDiffOn hu)
  have a := (allRules (testAction Ω) testLine test_line_rule (scalar f) (P Ω φ) 0 0 hf hd).2.2.1
  have b := (allRules (testAction Ω) testLine test_line_rule _ φ 0 1
    (smoothDeriv hf).2 (barDegree f)).2.1
  have x := (Currents.closedComponents hT.1 hc (act (scalar f) (P Ω φ))).2
  have y := (Currents.closedComponents hT.1 hc (act (formDelBar (scalar f)) φ)).1
  have anti : localRep.B Ω (P Ω φ) = - P Ω (localRep.B Ω φ) :=
    exterior_anti dzBar dz _ _ (fun i j a => by rw [zb,neg_neg])
      (wirtinger_comm testLine (fun v w x => test_comm w v x) _ _) φ
  rw [barB',show localRep.B Ω (act (scalar f) (P Ω φ)) = _ from a,anti] at x
  rw [delP,show P Ω (act (formDelBar (scalar f)) φ) = _ from b] at y
  rw [ddDC,(identities φ).2.1]
  have e (a : FunctionForm n) (ψ : TestForm Ω) :
      W (testAction Ω) a ψ = wedgeBilin (testAction Ω) n a ψ := rfl
  change T (W (testAction Ω) (scalar f) _) = T (Complex.I • W (testAction Ω) _ _)
  simp only [e,map_smul,map_neg,map_add,zero_add,pow_zero,pow_one,one_smul,neg_smul] at x y ⊢
  linear_combination -Complex.I * x - Complex.I * y

lemma hessDegree (u : Cn n → ℝ) : HasBidegree 1 1 (hessianForm u) := by
  intro I J h
  by_contra e
  apply h
  funext z
  simp only [hessianForm,Finset.sum_apply,Pi.smul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hn : ¬ (I = {i} ∧ J = {j}) := by rintro ⟨rfl,rfl⟩;simp at e
  rw [show formWedge (dz i) (dzBar j) = _ from cross i j]
  simp [basisForm,hn]

lemma unitRight (a : Form n) : formWedge a (unitForm n) = a := by
  funext I J
  unfold formWedge wedgeWith
  rw [sum_eq_single I,sum_eq_single J]
  · simp [unitForm,basisForm,formInversions]
  · intro L hL he
    have hn : J \ L ≠ ∅ := fun h => he (Subset.antisymm (mem_powerset.mp hL)
      (sdiff_eq_empty_iff_subset.mp h))
    simp [unitForm,basisForm,hn]
  · simp
  · intro K hK he
    have hn : I \ K ≠ ∅ := fun h => he (Subset.antisymm (mem_powerset.mp hK)
      (sdiff_eq_empty_iff_subset.mp h))
    simp [unitForm,basisForm,hn]
  · simp

lemma onePair (a : Fin 1 → Cn n) : elementaryProduct a = positivePair (a 0) := by
  simp [elementaryProduct,wedgeProduct,List.ofFn_succ,unitRight]

open scoped MatrixOrder ComplexOrder in
lemma hessPositive {z : Cn n} (h : ∀ v, (leviForm u z v).im = 0 ∧ 0 ≤ (leviForm u z v).re) :
    StronglyPositive 1 (formAt (hessianForm u) z) := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    partialZ i (partialZBar j (fun x => (u x : ℂ))) z
  have hp : A.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff,LinearMap.isPositive_iff_complex]
    intro x
    have eq : inner ℂ (A.toEuclideanLin x) x = conj (leviForm u z (star x.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toLpLin,Matrix.toLin'_apply]
      simp only [dotProduct,Pi.star_apply,Matrix.mulVec,map_sum,map_mul,Finset.mul_sum,
        Complex.star_def,leviForm,starRingEnd_self_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp [A];ring
    rw [eq]
    obtain ⟨hi,hr⟩ := h (star x.ofLp)
    constructor
    · apply Complex.ext <;> simp [hi]
    simpa using hr
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨n,fun _ => 1,fun k _ j => conj (b k j),fun _ => zero_le_one,?_⟩
  change (∑ i, ∑ j, (Complex.I * A i j) • w (dz i) (dzBar j)) = _
  rw [hb]
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,mul_sum,sum_smul,onePair,Complex.ofReal_one,one_smul,positivePair,
    starRingEnd_self_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  have ew (a b : Form n) : formWedge a b = w a b := rfl
  simp only [ew,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_sum,smul_smul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_comm]

lemma strongWedge {a b : Form n} (ha : StronglyPositive 1 a) (hb : StronglyPositive m b) :
    StronglyPositive (m+1) (formWedge a b) := by
  obtain ⟨r,c,x,hc,rfl⟩ := ha
  obtain ⟨s,d,y,hd,rfl⟩ := hb
  let e := (Fintype.equivFin (Fin r × Fin s)).symm
  refine ⟨_,fun k => c (e k).1 * d (e k).2,
    fun k => Fin.cons (x (e k).1 0) (y (e k).2),fun k => mul_nonneg (hc _) (hd _),?_⟩
  change w _ _ = _
  have hh (v : Cn n) (a : Fin m → Cn n) :
      elementaryProduct (Fin.cons v a) = w (positivePair v) (elementaryProduct a) := by
    simp [elementaryProduct,wedgeProduct,List.ofFn_succ];rfl
  rw [Equiv.sum_comp e (fun t => ((c t.1 * d t.2 : ℝ) : ℂ) •
    elementaryProduct (Fin.cons (x t.1 0) (y t.2))),Fintype.sum_prod_type]
  simp only [onePair,hh,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_sum,smul_smul,Complex.ofReal_mul]
  rw [sum_comm]
  simp only [mul_comm]

lemma actDegree {a : FunctionForm n} (ha : HasBidegree 1 1 a)
    {φ : TestForm Ω} (hφ : HasBidegree m m φ) : HasBidegree (m+1) (m+1) (act a φ) := by
  intro I J h
  unfold act W wedgeWith at h
  obtain ⟨K,hK,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨L,hL,h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hk := ha K L (fun e => h (by simp [e]))
  have hl := hφ (I \ K) (J \ L) (fun e => h (by simp [e]))
  rw [card_sdiff_of_subset (mem_powerset.mp hK),card_sdiff_of_subset (mem_powerset.mp hL)] at hl
  have := card_le_card (mem_powerset.mp hK)
  have := card_le_card (mem_powerset.mp hL)
  omega

lemma actPart {a : FunctionForm n} (ha : HasBidegree 1 1 a) (φ : TestForm Ω) :
    typePart (m+1) (m+1) (act a φ) =
    typePart (m+1) (m+1) (act a (typePart m m φ)) := by
  funext I J
  unfold typePart
  split
  next he =>
    unfold act W wedgeWith
    refine sum_congr rfl fun K hK => sum_congr rfl fun L hL => ?_
    by_cases h : a K L = 0
    · simp [h]
    have hd := ha K L h
    dsimp only
    rw [card_sdiff_of_subset (mem_powerset.mp hK),card_sdiff_of_subset (mem_powerset.mp hL),
      ite_eq_left (by omega)]
  rfl

lemma actPair (hp : p < n) (ht : PositiveCurrent p T) {a : FunctionForm n}
    (hd : HasBidegree 1 1 a) (φ : TestForm Ω) :
    T (act a φ) = T (act a (typePart (n-(p+1)) (n-(p+1)) φ)) := by
  rw [ht.1.2.2 (act a φ),ht.1.2.2 (act a (typePart _ _ φ)),
    show n-p = n-(p+1)+1 by omega,actPart hd]

lemma actPositive (hp : p < n) (ht : PositiveCurrent p T) {a : FunctionForm n}
    (hd : HasBidegree 1 1 a) (ha : SmoothFormOn Ω a) {φ : TestForm Ω}
    (hφ : StronglyPositiveTest (n-(p+1)) φ)
    (hs : ∀ z ∈ testSupport φ, StronglyPositive 1 (formAt a z)) :
    (T (act a φ)).im = 0 ∧ 0 ≤ (T (act a φ)).re := by
  apply ht.2
  rw [show n-p = n-(p+1)+1 by omega]
  refine ⟨actDegree hd hφ.1,fun z hz => ?_⟩
  change StronglyPositive _ (testAt (act a φ) z)
  rw [actAt ha]
  by_cases h : z ∈ testSupport φ
  · exact strongWedge (hs z h) (hφ.2 z hz)
  have he : testAt φ z = 0 := funext fun I => funext fun J => outside h I J
  refine ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  change w _ _ = _
  simp [he]

lemma smoothHessian (hu : ContDiffOn ℝ ∞ u Ω) :
    hessianForm u = Complex.I • formDel (formDelBar (scalar (fun x => (u x : ℂ)))) ∧
    SmoothFormOn Ω (hessianForm u) := by
  have eq : hessianForm u = Complex.I • formDel (formDelBar (scalar (fun x => (u x : ℂ)))) :=
    funext fun I => funext fun J => funext fun z => congrFun (congrFun (hessEq u z) I) J
  refine ⟨eq,?_⟩
  rw [eq]
  have h := (scalarFacts (Ω := Ω) (f := fun x => (u x : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hu)).1
  intro I J
  exact (contDiffOn_const (c := Complex.I)).smul ((smoothDeriv (smoothDeriv h).2).1 I J)

lemma smoothParts (hT : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hu : ContDiffOn ℝ ∞ u Ω) (φ : TestForm Ω) :
    T (act (scalar (fun x => ↑(u x))) (dd φ)) = T (act (hessianForm u) φ) := by
  rw [parts hT hc hu,(smoothHessian hu).1]
  change _ = T (wedgeBilin (testAction Ω) n (Complex.I • _) φ)
  rw [map_smul (wedgeBilin (testAction Ω) n),LinearMap.smul_apply];rfl

lemma smoothPotential (hu : BoundedPSH Ω u) (hs : ContDiffOn ℝ ∞ u Ω)
    (hm : PotentialProduct u T M) (φ : TestForm Ω) :
    M φ = T (act (scalar (fun z => (u z : ℂ))) φ) := by
  obtain ⟨g,hg,he⟩ := extension (compactSupport φ) (supportSub φ) hs
  obtain ⟨C,hC⟩ := hu.2 _ (compactSupport φ) (supportSub φ)
  have ha : ApproxOn (testSupport φ) u (fun _ => g) := by
    refine ⟨fun _ => hg,⟨C,fun _ z hz => ?_⟩,fun z hz => ?_⟩
    · simpa only [(he z hz).eq_of_nhds] using
        (show |g z| ≤ C by rw [(he z hz).eq_of_nhds];exact hC z hz)
    simp only [(he z hz).eq_of_nhds,tendsto_const_nhds]
  refine tendsto_nhds_unique (hm.2 φ _ ha) (tendsto_const_nhds.congr fun k => ?_)
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  rw [actScalar,scale_apply]
  have hf : ContDiffOn ℝ ∞ (fun z => (u z : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  rw [show testAction Ω _ (φ I J) z = _ from mult_apply hf _ _]
  by_cases h : z ∈ testSupport φ
  · rw [(he z h).eq_of_nhds]
  simp [outside h I J]

lemma approxMono {K L : Set (Cn n)} {g : ℕ → Cn n → ℝ} (h : ApproxOn L u g) (e : K ⊆ L) :
    ApproxOn K u g :=
  ⟨h.1,let ⟨C,hC⟩ := h.2.1; ⟨C,fun k z hz => hC k z (e hz)⟩,fun z hz => h.2.2 z (e hz)⟩

lemma stepLimit (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hm : PotentialProduct u T M) (hs : ∀ φ, S φ = currentDDcAction M φ)
    (φ : TestForm Ω) {g : ℕ → Cn n → ℝ} (hg : ApproxOn (testSupport (dd φ)) u g) :
    Tendsto (fun k => T (act (hessianForm (g k)) φ)) atTop (𝓝 (S φ)) := by
  rw [hs]
  refine (hm.2 (dd φ) g hg).congr fun k => ?_
  rw [← smoothParts ht hc (hg.1 k).contDiffOn]
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  rw [actScalar,scale_apply]
  exact (mult_apply (U := Ω) (f := fun x => (g k x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hg.1 k)).contDiffOn _ _).symm

lemma stepPos (hp : p < n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hu : BoundedPSH Ω u) (hm : PotentialProduct u T M)
    (hs : ∀ φ, S φ = currentDDcAction M φ) : PositiveCurrent (p+1) S := by
  refine ⟨⟨hp,hp,fun φ => ?_⟩,fun φ hφ => ?_⟩
  · let ψ := typePart (n-(p+1)) (n-(p+1)) φ
    obtain ⟨g,hg,-⟩ := approx ((compactSupport (dd φ)).union (compactSupport (dd ψ)))
      (Set.union_subset (supportSub _) (supportSub _)) hu
    refine tendsto_nhds_unique (stepLimit ht hc hm hs φ (approxMono hg Set.subset_union_left))
      ((stepLimit ht hc hm hs ψ (approxMono hg Set.subset_union_right)).congr fun k =>
        (actPair hp ht (hessDegree (g k)) φ).symm)
  obtain ⟨g,hg,he⟩ := approx ((compactSupport (dd φ)).union (compactSupport φ))
    (Set.union_subset (supportSub _) (supportSub _)) hu
  have hl := stepLimit ht hc hm hs φ (approxMono hg Set.subset_union_left)
  have hx (k) := actPositive hp ht (hessDegree (g k))
    (smoothHessian (Ω := Ω) (hg.1 k).contDiffOn).2 hφ
    (fun z hz => hessPositive (he k z (Or.inr hz)))
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr (fun k => (hx k).1.symm)),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun k => (hx k).2)⟩

theorem recursiveExists : AN05.Expected.recursiveExists := by
  intro n hn Ω p T ht hc us
  induction us with
  | nil =>
    intro _ _
    simp [RecursiveProduct,ht,hc]
  | cons u us ih =>
    intro hp hu
    rw [List.length_cons] at hp
    have hv := hu u (by simp)
    obtain ⟨⟨R,hR,hunique⟩,hr⟩ := ih (by omega) (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    obtain ⟨hpos,hcl⟩ := hr R hR
    obtain ⟨M,hm⟩ := potential hpos hv
    obtain ⟨S,hs⟩ := Currents.existsDDc M
    have he (Q) (hq : RecursiveProduct T (u :: us) Q) : Q = S := by
      rw [RecursiveProduct] at hq
      obtain ⟨R',N,hr',hn',he⟩ := hq
      obtain rfl := hunique R' hr'
      obtain rfl := potentialUnique hv hn' hm
      exact ContinuousLinearMap.ext fun φ => (he φ).trans (hs φ).symm
    refine ⟨⟨S,by change RecursiveProduct T (u :: us) S; rw [RecursiveProduct];exact ⟨R,M,hR,hm,hs⟩,he⟩,fun Q hq => ?_⟩
    rw [he Q hq,List.length_cons,← Nat.add_assoc]
    exact ⟨stepPos (by omega) hpos hcl hv hm hs,ddClosed hs⟩

theorem recursiveSmooth : AN05.Expected.recursiveSmooth := by
  intro n hn Ω p T ht hc u us hp hu hs R S hR hS
  rw [List.length_cons] at hp
  obtain ⟨he,h⟩ := recursiveExists hn ht hc us (by omega)
    (fun v hv => hu v (List.mem_cons_of_mem _ hv))
  obtain ⟨hr,hc'⟩ := h R hR
  rw [RecursiveProduct] at hS
  obtain ⟨Q,M,hQ,hm,heq⟩ := hS
  obtain rfl := he.unique hQ hR
  intro φ
  refine ⟨act (hessianForm u) φ,fun z _ => actAt (smoothHessian hs).2 φ z,?_⟩
  rw [heq]
  exact (smoothPotential (hu u (by simp)) hs hm (dd φ)).trans (smoothParts hr hc' hs φ)

variable {a : FunctionForm n}

lemma commuteDeriv (ha : SmoothFactor Ω a) (φ : TestForm Ω) :
    P Ω (act a φ) = act a (P Ω φ) ∧ localRep.B Ω (act a φ) = act a (localRep.B Ω φ) := by
  have h := allRules (testAction Ω) testLine test_line_rule a φ 1 1 ha.1 ha.2.1
  have hp := actZero (smoothDeriv ha.1).1 (fun z hz => (ha.2.2 z hz).2.1) φ
  have hb := actZero (smoothDeriv ha.1).2 (fun z hz => (ha.2.2 z hz).2.2) φ
  unfold act at hp hb
  constructor
  · rw [show P Ω (act a φ) = _ from h.2.1,hp]
    norm_num [act,P]
  rw [show localRep.B Ω (act a φ) = _ from h.2.2.1,hb]
  norm_num [act,localRep.B]

lemma commuteDD (ha : SmoothFactor Ω a) (φ : TestForm Ω) :
    dd (act a φ) = act a (dd φ) := by
  rw [ddDC,ddDC,(identities _).2.1,(identities _).2.1,(commuteDeriv ha φ).2,
    (commuteDeriv ha _).1]
  exact (map_smul (wedgeBilin (testAction Ω) n a) _ _).symm

def wedgeCLM (a : FunctionForm n) : TestForm Ω →L[ℂ] TestForm Ω where
  toLinearMap := wedgeBilin (testAction Ω) n a
  cont := by
    apply continuous_pi
    intro I
    apply continuous_pi
    intro J
    change Continuous (fun φ : TestForm Ω => act a φ I J)
    unfold act W wedgeWith
    apply continuous_finsetSum
    intro K _
    apply continuous_finsetSum
    intro L _
    let c := (-1 : ℂ) ^ (formInversions K (I \ K) + L.card * (I \ K).card +
        formInversions L (J \ L))
    exact (TestFunction.postcompCLM (Ω := Ω) (n := ⊤)
      (ContinuousLinearMap.mul ℂ ℂ c)).continuous.comp
        ((mult Ω (a K L)).continuous.comp (proj (I \ K) (J \ L)).continuous)

lemma scaleComm (ha : SmoothFactor Ω a) (φ : TestForm Ω)
    (g : Cn n → ℝ) (hg : ContDiff ℝ ∞ g) :
    act a (scaleTest g hg φ) = scaleTest g hg (act a φ) := by
  funext I J
  apply TestFunction.ext
  intro z
  have he : testAt (scaleTest g hg φ) z = (g z : ℂ) • testAt φ z :=
    funext fun K => funext fun L => scale_apply g hg φ K L z
  rw [scale_apply]
  change testAt (act a (scaleTest g hg φ)) z I J = (g z : ℂ) * testAt (act a φ) z I J
  rw [actAt ha.1,he,actAt ha.1]
  exact congrFun (congrFun (map_smul (w (formAt a z)) (g z : ℂ) (testAt φ z)) I) J

lemma commutePotential {R N : Current Ω} (ha : SmoothFactor Ω a) (hu : BoundedPSH Ω u)
    (hr : ∀ φ, R φ = T (act a φ)) (hm : PotentialProduct u T M)
    (hn : PotentialProduct u R N) (φ : TestForm Ω) : N φ = M (act a φ) := by
  obtain ⟨g,hg,-⟩ := approx ((compactSupport φ).union (compactSupport (act a φ)))
    (Set.union_subset (supportSub _) (supportSub _)) hu
  refine tendsto_nhds_unique (hn.2 φ g (approxMono hg Set.subset_union_left))
    ((hm.2 (act a φ) g (approxMono hg Set.subset_union_right)).congr ?_)
  intro k
  rw [hr,scaleComm ha]

lemma commuteList {R : Current Ω} (ha : SmoothFactor Ω a)
    (hr : ∀ φ, R φ = T (act a φ)) (us : List (Cn n → ℝ))
    (hu : ∀ u ∈ us, BoundedPSH Ω u) :
    ∀ S Q, RecursiveProduct T us S → RecursiveProduct R us Q → ∀ φ, Q φ = S (act a φ) := by
  induction us with
  | nil =>
    intro S Q hs hq
    rw [RecursiveProduct] at hs hq
    rwa [hs,hq]
  | cons u us ih =>
    intro S Q hs hq φ
    rw [RecursiveProduct] at hs hq
    obtain ⟨A,M,hA,hm,he⟩ := hs
    obtain ⟨B,N,hB,hn,hf⟩ := hq
    have hi := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)) A B hA hB
    rw [hf,he]
    change N (dd φ) = M (dd (act a φ))
    rw [commuteDD ha,commutePotential ha (hu u (by simp)) hi hm hn]

theorem recursiveCommute : AN05.Expected.recursiveCommute := by
  intro n hn Ω p T ht hc us hp hu a ha
  let R : Current Ω := T.comp (wedgeCLM a)
  have hr (φ) : R φ = T (act a φ) := rfl
  refine ⟨R,fun φ => ⟨act a φ,fun z _ => actAt ha.1 φ z,hr φ⟩,
    ⟨⟨by omega,by omega,fun φ => actPair (by omega) ht ha.2.1 φ⟩,fun φ hφ =>
      actPositive (by omega) ht ha.2.1 ha.1 hφ
        (fun z hz => (ha.2.2 z (supportSub φ hz)).1)⟩,?_,?_⟩
  · intro φ
    have h := hc (act a φ)
    rw [delP,barB',(commuteDeriv ha _).1,(commuteDeriv ha _).2] at h
    rw [hr,delP,barB']
    change T (wedgeBilin (testAction Ω) n a (_ + _)) = 0
    rw [map_add]
    exact h
  intro S Q hs hq φ
  exact ⟨act a φ,fun z _ => actAt ha.1 φ z,commuteList ha hr us hu S Q hs hq φ⟩

end FourVolumes.AN05.Recursive
