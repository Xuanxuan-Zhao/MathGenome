import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionTransport

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures SimpleSpec Filter Topology
open scoped ContDiff Manifold
open Classical
set_option maxHeartbeats 1200000

namespace Reflection
def t (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => t k n * (-(8^k)) / (8^(n+1)-1)

lemma st (k : ℕ) : Summable (t k) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have h : (8:ℝ)^(k+1) ≤ 8^n := pow_le_pow_right₀ (by norm_num) hn
  have h1 : (1:ℝ) ≤ 8^n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at h
  rw [t, norm_div, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 8^k),
    pow_succ, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 8^n*8-1), div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (norm_nonneg (t k n)) (show (0:ℝ) ≤ 8^n*8-1-2*8^k by linarith)]

lemma shift (k n : ℕ) : t (k+1) n = 8^n * t k n := by
  induction n with
  | zero => simp [t]
  | succ n ih => rw [t,ih,t,pow_succ (8:ℝ) k,pow_succ (8:ℝ) n]; ring

lemma total (k : ℕ) : HasSum (t (k+1)) 0 := by
  have recsum (m : ℕ) : ∑' n, t (m+1) n = (1-8^m) * ∑' n, t m n := by
    have a := (hasSum_nat_add_iff' 1).mpr (st (m+1)).hasSum
    have b := (hasSum_nat_add_iff' 1).mpr (st m).hasSum
    have h := b.add ((st m).hasSum.mul_right (-(8^m)))
    have eq := a.unique (h.congr_fun (g := fun n => t (m+1) (n+1)) (by
      intro n
      simp only [shift,t]
      have h1 : (1:ℝ) ≤ 8^n := one_le_pow₀ (by norm_num)
      have h2 : (8:ℝ)^(n+1)-1 ≠ 0 := by rw [pow_succ]; linarith
      field_simp
      ring))
    simp only [Finset.sum_range_one,t] at eq
    linarith
  rw [(st (k+1)).hasSum_iff]
  induction k with
  | zero => simp [recsum 0]
  | succ k ih => rw [recsum (k+1), ih, mul_zero]

def v (k n : ℕ) := (-1:ℝ)^k * t (k+1) n / (1+8^n)
def C := ∑' n, v 0 n
def w (k n : ℕ) := v k n / C
def b (n : ℕ) := -((8:ℝ)^n)

lemma sv (k : ℕ) : HasSum (v k) C := by
  induction k with
  | zero =>
    apply Summable.hasSum
    apply Summable.of_norm_bounded (st 1).norm
    intro n
    simp only [v,pow_zero,one_mul,zero_add,norm_div]
    exact div_le_self (norm_nonneg _) (by rw [Real.norm_of_nonneg (by positivity)]; simp)
  | succ k ih =>
    have h := ih.sub ((total k).mul_left ((-1:ℝ)^k))
    rw [mul_zero,sub_zero] at h
    apply h.congr_fun
    intro n
    unfold v
    rw [shift (k+1),pow_succ (-1:ℝ)]
    field_simp
    ring

lemma nz : C ≠ 0 := by
  have h : ∀ n : ℕ, ‖t 1 (n+1)‖ ≤ 2 := by
    intro n
    induction n with
    | zero => norm_num [t]
    | succ n ih =>
      have e : (8:ℝ)^2 ≤ 8^(n+1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [t,norm_div,norm_mul,Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 8^(n+1+1)-1),
        div_le_iff₀ (by linarith)]
      norm_num at ih ⊢
      linarith
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_left (1/4)
  have a := (hasSum_nat_add_iff' 1).mpr (sv 0)
  have j := a.norm_le_of_bounded g (by
    intro n
    simp only [v,pow_zero,one_mul,zero_add,norm_div,Real.norm_of_nonneg (by positivity :
      (0:ℝ) ≤ 1+8^n*8),one_div,inv_pow,pow_succ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (h n) (by positivity : (0:ℝ) ≤ 8^n)])
  intro e
  norm_num [e,v,t] at j

lemma weight (k n : ℕ) : w (k+1) n = w k n * b n := by
  unfold w b v
  rw [shift (k+1), pow_succ (-1:ℝ)]
  ring

lemma sw (k : ℕ) : HasSum (w k) 1 := by
  have h := (sv k).div_const C
  rw [div_self nz] at h
  exact h

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

structure Split (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  L : Set E
  cu : IsClosed U
  cl : IsClosed L
  du : UniqueDiffOn ℝ U
  cv : Convex ℝ L
  ne : (interior L).Nonempty
  cover : U ∪ L = univ
  A : E →L[ℝ] E
  B : E →L[ℝ] E
  sum : A + B = ContinuousLinearMap.id ℝ E
  maps : ∀ n, MapsTo (A + b n • B) L U
  fix : ∀ n x, x ∈ U → x ∈ L → (A + b n • B) x = x

variable (D : Split E)
def R (n : ℕ) := D.A + b n • D.B
def term (k : ℕ) (f : E → F) (n : ℕ) (x : E) := w k n • f (R D n x)
def extend (k : ℕ) (f : E → F) (x : E) :=
  if x ∈ D.U then f x else ∑' n, term D k f n x

omit [CompleteSpace F] in
lemma upper (k : ℕ) (f : E → F) : EqOn (extend D k f) f D.U :=
  fun _ hx => ite_eq_left hx

lemma lower (k : ℕ) (f : E → F) :
    EqOn (extend D k f) (fun x => ∑' n, term D k f n x) D.L := by
  intro x hx
  by_cases h : x ∈ D.U
  · rw [upper D k f h]
    have a := (sw k).smul_const (f x)
    rw [one_smul] at a
    exact (a.congr_fun (g := fun n => term D k f n x) fun n => by
      simp only [term,R,D.fix n x h hx]).tsum_eq.symm
  · exact ite_eq_right h

structure Good (f : E → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f D.U
  supp : ∃ K : Set E, IsCompact K ∧ ∀ x ∈ D.U, x ∉ K → f x = 0

variable {D} {f : E → F}
omit [CompleteSpace F] in
lemma Good.bound (h : Good D f) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ D.L, ‖term D k f n x‖ ≤ u n := by
  obtain ⟨K,cK,e⟩ := h.supp
  obtain ⟨a,ha⟩ := (cK.inter_right D.cu).exists_bound_of_continuousOn
    (h.smooth.continuousOn.mono inter_subset_right)
  refine ⟨_,(sw k).summable.norm.mul_right |a|,?_⟩
  intro n x hx
  rw [term,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hy : R D n x ∈ D.U := D.maps n hx
  by_cases y : R D n x ∈ K
  · exact (ha _ ⟨y,hy⟩).trans (le_abs_self _)
  · rw [e _ hy y,norm_zero]
    exact abs_nonneg _

lemma Good.cont (h : Good D f) (k : ℕ) : Continuous (extend D k f) := by
  obtain ⟨u,su,hu⟩ := h.bound k
  have c : ContinuousOn (fun x => ∑' n, term D k f n x) D.L :=
    continuousOn_tsum (fun n => (h.smooth.continuousOn.comp (R D n).continuous.continuousOn
      (D.maps n)).const_smul _) su hu
  rw [← continuousOn_univ,← D.cover]
  exact (h.smooth.continuousOn.congr (upper D k f)).union_of_isClosed
    (c.congr (lower D k f)) D.cu D.cl

def part (D : Split E) (f : E → F) (T : E →L[ℝ] E) (x : E) :=
  (fderivWithin ℝ f D.U x).comp T

omit [CompleteSpace F] in
lemma Good.component (h : Good D f) (T : E →L[ℝ] E) : Good D (Reflection.part D f T) := by
  obtain ⟨K,cK,e⟩ := h.supp
  refine ⟨(h.smooth.fderivWithin D.du (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiffOn_const,
    K,cK,?_⟩
  intro x hx ho
  have a : f =ᶠ[𝓝[D.U] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (cK.isClosed.isOpen_compl.mem_nhds ho)] with y hy h'
    exact e y hy h'
  have z : HasFDerivWithinAt f (0 : E →L[ℝ] F) D.U x :=
    (hasFDerivWithinAt_const (0 : F) x D.U).congr_of_eventuallyEq a (e x hx ho)
  rw [Reflection.part,z.fderivWithin (D.du x hx)]
  rfl

lemma Good.summable (h : Good D f) (k : ℕ) {x : E} (hx : x ∈ D.L) :
    Summable fun n => term D k f n x := by
  obtain ⟨u,su,hu⟩ := h.bound k
  exact Summable.of_norm_bounded su fun n => hu n x hx

def derivExt (D : Split E) (k : ℕ) (f : E → F) (x : E) :=
  extend D k (part D f D.A) x + extend D (k+1) (part D f D.B) x

lemma Good.inside (h : Good D f) (k : ℕ) {x : E} (hx : x ∈ interior D.L) :
    HasFDerivAt (extend D k f) (derivExt D k f x) x := by
  let a := term D k (part D f D.A)
  let c := term D (k+1) (part D f D.B)
  obtain ⟨u,su,hu⟩ := (h.component D.A).bound k
  obtain ⟨v,sv,hv⟩ := (h.component D.B).bound (k+1)
  have dt : ∀ n, ∀ y ∈ interior D.L, HasFDerivAt (term D k f n) (a n y + c n y) y := by
    intro n y hy
    have df := (h.smooth.differentiableOn (by simp) _ (D.maps n (interior_subset hy))).hasFDerivWithinAt
    have m : MapsTo (R D n) D.L D.U := D.maps n
    have d := ((df.comp y (R D n).hasFDerivAt.hasFDerivWithinAt m).hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hy)).const_smul (w k n)
    simp only [a,c,term,part,weight,mul_smul]
    simp only [R,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,smul_add] at d
    exact d
  have e := hasFDerivAt_tsum_of_isPreconnected (f' := fun n y => a n y + c n y)
    (su.add sv) isOpen_interior D.cv.interior.isPreconnected dt
    (fun n y hy => (norm_add_le _ _).trans (add_le_add (hu n y (interior_subset hy))
      (hv n y (interior_subset hy)))) hx (h.summable k (interior_subset hx)) hx
  have xl := interior_subset hx
  rw [derivExt,lower D _ _ xl,lower D _ _ xl,
    ← ((h.component D.A).summable k xl).tsum_add ((h.component D.B).summable (k+1) xl)]
  apply e.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact lower D _ _ hy

lemma Good.derivative (h : Good D f) (k : ℕ) (x : E) :
    HasFDerivAt (extend D k f) (derivExt D k f x) x := by
  rw [← hasFDerivWithinAt_univ,← D.cover]
  apply HasFDerivWithinAt.union
  · by_cases hx : x ∈ D.U
    · rw [derivExt,upper D _ _ hx,upper D _ _ hx,part,part,
        ← ContinuousLinearMap.comp_add,D.sum,ContinuousLinearMap.comp_id]
      exact (h.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt.congr
        (upper D k f) (upper D k f hx)
    · exact .of_notMem_closure (by rwa [D.cu.closure_eq])
  · have eq : closure (interior D.L) = D.L :=
      (D.cv.closure_interior_eq_closure_of_nonempty_interior D.ne).trans D.cl.closure_eq
    rw [← eq]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (h.inside k hy).differentiableAt.differentiableWithinAt)
      D.cv.interior isOpen_interior (fun _ _ => (h.cont k).continuousWithinAt)
    have cont : Continuous (derivExt D k f) :=
      ((h.component D.A).cont k).add ((h.component D.B).cont (k+1))
    apply (cont.continuousWithinAt (x := x) (s := interior D.L)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (h.inside k hy).fderiv.symm

lemma smooth (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : E → G}, Good D g → ∀ k, ContDiff ℝ n (extend D k g) := by
  induction n with
  | zero =>
    intro G _ _ _ g h k
    simpa using (contDiff_zero.mpr (h.cont k) : ContDiff ℝ 0 _)
  | succ n ih =>
    intro G _ _ _ g h k
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨derivExt D k g,(ih (h.component D.A) k).add (ih (h.component D.B) (k+1)),h.derivative k⟩

open Metric SmoothManifolds.ModelData

omit [CompleteSpace F] in
lemma localize [FiniteDimensional ℝ E] {x : E} {s : Set E}
    (h : ∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ ∞ f s y) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g s ∧
      (∃ K : Set E, IsCompact K ∧ ∀ y ∈ s, y ∉ K → g y = 0) ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,m⟩ := Metric.mem_nhdsWithin_iff.mp h
  let p : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  have z : ∀ y ∉ closedBall x (r/2), p y • f y = 0 := by
    intro y hy
    rw [p.zero_of_le_dist (le_of_not_ge hy),zero_smul]
  refine ⟨fun y => p y • f y,?_,⟨_,isCompact_closedBall x (r/2),fun y _ => z y⟩,?_⟩
  · intro y hy
    by_cases a : y ∈ closedBall x (r/2)
    · have d : dist y x ≤ r/2 := a
      have b' : ContDiffWithinAt ℝ ∞ f s y := m ⟨mem_ball.mpr (by linarith),hy⟩
      exact p.contDiffWithinAt.smul b'
    · refine (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq ?_ (z y a)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds a)]
        with u hu
      exact z u hu
  · filter_upwards [p.eventuallyEq_one] with y hy
    change p y = 1 at hy
    rw [hy,one_smul]

def half (n : ℕ) : Split (Euclidean (n+1)) := by
  let i := Fin.last n
  let l : Euclidean (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let B := l.smulRight (fun _ : Fin (n+1) => (1:ℝ))
  let A := ContinuousLinearMap.id ℝ (Euclidean (n+1)) - B
  refine ⟨{x | 0 ≤ l x},{x | l x ≤ 0},isClosed_le continuous_const l.continuous,
    isClosed_le l.continuous continuous_const,uniqueDiffOn_convex
      (convex_halfSpace_ge l.isLinear 0) ?_,convex_halfSpace_le l.isLinear 0,?_,?_,A,B,
    sub_add_cancel _ _,?_,?_⟩
  · exact ⟨fun _ => 1,mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds (by change (0:ℝ) < 1; norm_num)))⟩
  · exact ⟨fun _ => -1,mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by change (-1:ℝ) < 0; norm_num)))⟩
  · exact eq_univ_of_forall fun x => le_total 0 (l x)
  · intro j x hx
    change l x ≤ 0 at hx
    change 0 ≤ (x i - l x * 1 + b j * (l x * 1))
    change 0 ≤ l x - l x * 1 + b j * (l x * 1)
    simp only [mul_one,sub_self,zero_add]
    exact mul_nonneg_of_nonpos_of_nonpos (by unfold b; simp) hx
  · intro j x hx hy
    have z : l x = 0 := le_antisymm hy hx
    simp [A,B,z]

lemma modelExtension {n : ℕ} {k : SmoothManifolds.ModelKind} {x : Euclidean n}
    {g : Euclidean n → F}
    (h : ∀ᶠ y in 𝓝[modelSet n k] x, ContDiffWithinAt ℝ ∞ g (modelSet n k) y) :
    ∃ p, ContDiff ℝ ∞ p ∧ p =ᶠ[𝓝[modelSet n k] x] g := by
  obtain ⟨p,cp,hp,ep⟩ := localize h
  cases k with
  | euclidean => exact ⟨p,contDiffOn_univ.mp cp,ep.filter_mono nhdsWithin_le_nhds⟩
  | halfSpace =>
    cases n with
    | zero => exact ⟨p,contDiffOn_univ.mp cp,ep.filter_mono nhdsWithin_le_nhds⟩
    | succ n =>
      have a : Good (half n) p := ⟨cp,hp⟩
      refine ⟨extend (half n) 0 p,contDiff_infty.mpr (fun m => smooth m a 0),?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ep] with y hy he
      exact (upper (half n) 0 p hy).trans he

end Reflection

open TOP05.Collars SmoothManifolds.ModelData

theorem ambientChange {M : Geometry.Space} {d : ℕ} {f : M → Euclidean d} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,Euclidean d) ∞ f y) :
    Change (extChartAt M.model x) f x := by
  let e := extChartAt M.model x
  have hr : range M.model = modelSet M.dim M.kind := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      rw [M.inclusion]
      exact q.property
    · exact fun h => ⟨⟨p,h⟩,M.inclusion _⟩
  have h : ∀ᶠ y in 𝓝[modelSet M.dim M.kind] (e x),
      ContDiffWithinAt ℝ ∞ (f ∘ e.symm) (modelSet M.dim M.kind) y := by
    rw [← hr,← map_extChartAt_nhds (I := M.model) x, eventually_map]
    filter_upwards [hf,extChartAt_source_mem_nhds (I := M.model) x] with y hy ys
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hy.comp_contMDiffWithinAt_of_eq
        (contMDiffWithinAt_extChartAt_symm_range x (e.map_source ys)) (e.left_inv ys))
  obtain ⟨p,cp,ep⟩ := Reflection.modelExtension h
  apply Change.by_map cp
  have eq : ∀ᶠ y in 𝓝 x, p (e y) = (f ∘ e.symm) (e y) := by
    rw [← hr,← map_extChartAt_nhds (I := M.model) x] at ep
    exact ep
  filter_upwards [eq,extChartAt_source_mem_nhds (I := M.model) x] with y hy ys
  exact hy.trans (congrArg f (e.left_inv ys))

theorem localInverse {M N : Geometry.Space} (f : Geometry.Diffeo M N) :
    Triangulations.Restriction.LocalInverse N M f.symm := by
  intro x
  let z := f.symm x
  let e := chartAt (CSpace M) z
  refine ⟨e,chart_mem_atlas _ z,mem_chart_source _ z,?_⟩
  have hf : ∀ᶠ y in 𝓝 z, ContMDiffAt M.model 𝓘(ℝ,Euclidean N.dim) ∞
      (extChartAt N.model x ∘ f) y := by
    have hx : f z ∈ (chartAt (CSpace N) x).source := by
      rw [show f z = x from f.apply_symm_apply x]
      exact mem_chart_source _ _
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (CSpace N) x).open_source.mem_nhds hx)] with y hy
    exact (contMDiffAt_extChartAt' (I := N.model) hy).comp y (f.contMDiff y)
  have H := Change.pull (ambientChange hf) (f := f.symm) (y := x)
    f.symm.continuous.continuousAt rfl
  rw [show ⇑(extChartAt M.model z) = coords e from funext (ext_value z),
    show (extChartAt N.model x ∘ f) ∘ f.symm = ⇑(extChartAt N.model x) from
      funext fun y => congrArg _ (f.apply_symm_apply y)] at H
  exact H

theorem smoothTransportOfCharts
    (loc : ∀ {M N : Geometry.Space} (f : Geometry.Diffeo M N),
      Triangulations.Restriction.LocalInverse N M f.symm) : smoothTransport := by
  intro M N S P f
  by_cases ne : Nonempty M
  · let x := Classical.choice ne
    have dim : M.dim = N.dim := by
      have e := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
      change Module.finrank ℝ (SmoothManifolds.ModelData.Euclidean M.dim) =
        Module.finrank ℝ (SmoothManifolds.ModelData.Euclidean N.dim) at e
      simpa [SmoothManifolds.ModelData.Euclidean] using e
    have emb : GEO12.Embedding N M f.symm :=
      ⟨⟨f.symm.contMDiff,fun y =>
        (f.symm.mfderivToContinuousLinearEquiv (by simp) y).injective⟩,f.symm.toHomeomorph.isEmbedding⟩
    have inv := Triangulations.Restriction.inverse_charts dim emb (loc f)
    apply (Triangulations.regular_restriction (P.h.trans f.toHomeomorph) f.symm P.h
      ⟨P.finite,P.smooth⟩ (Subset.refl _) _ inv).2
    intro z
    change (P.h.symm (f.symm (f (P.h z)))).val = _
    rw [f.symm_apply_apply,P.h.symm_apply_apply]
  · intro s _ c _ x
    exact (ne ⟨P.h x⟩).elim

theorem smoothTransportProof : smoothTransport := smoothTransportOfCharts localInverse

end IndexGeometry.TOP08.Subdivision
