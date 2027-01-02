import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bernstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum
import Mathlib.Analysis.Matrix.Normed
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.Parabolic

variable {X : Type} [TopologicalSpace X] {x : X}

private lemma weighted {D : Directions X x} {f g : X → ℝ}
    (hf : Regular D f) (hg : Regular D g) (a b : ℝ) :
    Regular D (fun z => a * f z + b * g z) ∧
    L D (fun z => a * f z + b * g z) = a * L D f + b * L D g := by
  have h₀ : HasDerivAt ((fun z => a * f z + b * g z) ∘ D.drift)
      (a * deriv (f ∘ D.drift) 0 + b * deriv (g ∘ D.drift) 0) 0 :=
    (hf.1.hasDerivAt.const_mul a).add (hg.1.hasDerivAt.const_mul b)
  have he (i : Fin D.n) :
      deriv ((fun z => a * f z + b * g z) ∘ D.path i) =ᶠ[𝓝 0]
        fun r => a * deriv (f ∘ D.path i) r + b * deriv (g ∘ D.path i) r := by
    filter_upwards [(hf.2 i).1,(hg.2 i).1] with r hr hs
    exact ((hr.hasDerivAt.const_mul a).add (hs.hasDerivAt.const_mul b)).deriv
  have hi (i : Fin D.n) := ((((hf.2 i).2.hasDerivAt.const_mul a).add
    ((hg.2 i).2.hasDerivAt.const_mul b)).congr_of_eventuallyEq (he i))
  refine ⟨⟨h₀.differentiableAt,fun i => ⟨?_,(hi i).differentiableAt⟩⟩,?_⟩
  · filter_upwards [(hf.2 i).1,(hg.2 i).1] with r hr hs
    exact ((hr.hasDerivAt.const_mul a).add (hs.hasDerivAt.const_mul b)).differentiableAt
  have hh (i : Fin D.n) := (hi i).deriv
  simp only [L,h₀.deriv,hh,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable [CompactSpace X]

private lemma affineBound (A : Field X) (u : ℝ → X → ℝ) (a b B K : ℝ)
    (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hi : ∀ x, u a x ≤ B)
    (hp : ∀ t ∈ Ioc a b, ∀ x, Regular (A t x) (u t) ∧
      ∃ d, HasDerivWithinAt (fun r => u r x) d (Iio t) t ∧ d - L (A t x) (u t) ≤ K) :
    ∀ x, u b x ≤ B + K * (b-a) := by
  intro z
  apply sub_nonneg.mp
  let v : ℝ → X → ℝ := fun r _ => B + K * (r-a)
  refine comparison univ a b 0 A (fun _ _ => 0) (fun r y => v r y - u r y)
    isCompact_univ (ContinuousOn.sub ?_ hc) ?_ ?_ b ⟨hab,le_rfl⟩ z (mem_univ z)
  · change ContinuousOn (fun p : ℝ × X => B + K * (p.1-a)) _
    fun_prop
  · intro y _
    simpa [v] using sub_nonneg.mpr (hi y)
  intro t ht y _ _
  obtain ⟨hr,d,hd,hle⟩ := hp t ht y
  refine ⟨univ_mem,le_rfl,differenceSuper (u := v) (v := u) (du := K) ?_ hr ?_ hd ?_⟩
  · simp [Regular,v,Function.comp_def]
  · have hv : HasDerivAt (fun s => v s y) K t := by
      simpa only [v,mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul K).const_add B
    exact hv.hasDerivWithinAt
  · simpa [v,L,Function.comp_def] using hle

private lemma absorb {r δ C E f p q : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ δ) (hc : 0 ≤ C) (hf : 0 ≤ f)
    (hp : p ≤ C * (1 + f)) (hq : q ≤ E - 2 * f) :
    f + r * p + (1 + δ*C) * q ≤ δ*C + (1 + δ*C) * E := by
  have hrc := mul_le_mul_of_nonneg_right hr' hc
  have hd := hr.trans hr'
  have ha : 0 ≤ 1 + δ*C := by positivity
  linarith only [mul_le_mul_of_nonneg_left hp hr, mul_le_mul_of_nonneg_left hq ha,
    hrc, mul_le_mul_of_nonneg_right hrc hf, mul_nonneg ha hf]

theorem bernsteinStep : bernsteinStepSpec := by
  intro δ B C E hd hC
  let w := 1 + δ*C
  have hw : 0 ≤ w := by unfold w; positivity
  let K := δ*C + w * E
  refine ⟨(w*B + K*δ) / δ, ?_⟩
  intro X inst compact A u v a b len cu cv nn evol z
  have hab : a ≤ b := sub_nonneg.mp (len.symm ▸ hd.le : 0 ≤ b-a)
  let F : ℝ → X → ℝ := fun t x => (t-a)*u t x + w*v t x
  have bound : F b z ≤ w*B + K*(b-a) := by
    apply affineBound A F a b (w*B) K hab _ _ _ z
    · exact (((continuous_fst.sub continuous_const).continuousOn.mul cu).add
        (continuousOn_const.mul cv))
    · intro x
      simpa [F] using mul_le_mul_of_nonneg_left (nn a ⟨le_rfl,hab⟩ x).2.2 hw
    intro t ht x
    obtain ⟨hf,hg,p,q,hp,hq,ep,eq⟩ := evol t ht x
    obtain ⟨hr,hl⟩ := weighted hf hg (t-a) w
    have dr := ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt (s := Iio t)
    refine ⟨hr,_,(dr.mul hp).add (hq.const_mul w),?_⟩
    change 1 * u t x + (t-a)*p + w*q - L (A t x)
      (fun r => (t-a)*u t r + w*v t r) ≤ K
    rw [hl]
    have h := absorb (sub_nonneg.mpr ht.1.le)
      (show t-a ≤ δ by linarith [ht.2]) hC (nn t ⟨ht.1.le,ht.2⟩ x).1 ep eq
    unfold K w
    linarith only [h]
  unfold F at bound
  rw [len] at bound
  rw [le_div_iff₀ hd,mul_comm]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg hw (nn b ⟨hab,le_rfl⟩ z).2.1)) bound

theorem bernstein : bernsteinSpec := by
  intro X inst compact T A y cont nn base evol m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hs
    by_cases hT : s < T
    · cases m with
      | zero =>
        obtain ⟨B,hB⟩ := base
        exact ⟨B,fun t ht => hB t ⟨hs.le.trans ht.1,ht.2⟩⟩
      | succ n =>
        let δ := s / 2
        have hd : 0 < δ := half_pos hs
        have hdT : δ < T := (half_lt_self hs).trans hT
        have low : ∀ k < n+1, TailBound (y k) δ T := fun k hk => ih k hk δ hd
        obtain ⟨B,hB⟩ := low n (Nat.lt_succ_self n)
        obtain ⟨C,hC,high⟩ := evol (n+1) δ hd.le hdT low
        obtain ⟨E,hE,prev⟩ := evol n δ hd.le hdT
          (fun k hk => low k (Nat.lt_succ_of_lt hk))
        obtain ⟨R,step⟩ := bernsteinStep δ B C (E * (1+B)) hd hC
        refine ⟨R, ?_⟩
        intro b hb z
        let a := b - δ
        have ha : δ ≤ a := by unfold a δ; linarith [hb.1]
        have hab : a ≤ b := sub_le_self _ hd.le
        have len : b-a = δ := by unfold a; ring
        have sub : Icc a b ×ˢ (univ : Set X) ⊆ Ico 0 T ×ˢ univ :=
          fun _ hp => ⟨⟨hd.le.trans (ha.trans hp.1.1),hp.1.2.trans_lt hb.2⟩,hp.2⟩
        refine step A (y (n+1)) (y n) a b len ((cont _).mono sub) ((cont _).mono sub) ?_ ?_ z
        · intro t ht x
          have ht₀ : t ∈ Ico 0 T := ⟨hd.le.trans (ha.trans ht.1),ht.2.trans_lt hb.2⟩
          exact ⟨nn _ t ht₀ x,nn _ t ht₀ x,hB t ⟨ha.trans ht.1,ht₀.2⟩ x⟩
        intro t ht x
        have ht' : t ∈ Ioo δ T := ⟨ha.trans_lt ht.1,ht.2.trans_lt hb.2⟩
        have ht₀ : t ∈ Ico 0 T := ⟨hd.le.trans ht'.1.le,ht'.2⟩
        obtain ⟨hf,p,hp,ep⟩ := high t ht' x
        obtain ⟨hg,q,hq,eq⟩ := prev t ht' x
        refine ⟨hf,hg,p,q,hp,hq,ep.trans (sub_le_self _ (by
          exact mul_nonneg (by norm_num) (nn _ t ht₀ x))),?_⟩
        exact eq.trans (sub_le_sub (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hB t ⟨ht'.1.le,ht'.2⟩ x)) hE) le_rfl)
    exact ⟨0,fun _ ht => (hT (ht.1.trans_lt ht.2)).elim⟩

end IndexGeometry.GEO12.Parabolic

open scoped Manifold ContDiff Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Parabolic
open Geometry VectorField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace LocalMetric
variable {M : Manifold} (g : RiemannianMetric M) (x : M)
local notation "E" => Model M
local notation "ι" => Fin M.dim
local notation "e" => extChartAt M.model x
local notation "p" => (extChartAt M.model x x)
local notation "b" => basis x
local notation "G" => gram g x (basis x)
local notation "A" => (gram g x (basis x))⁻¹
lemma pos : (G).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv => ?_⟩
  · ext i j
    exact g.symm x _ _
  have h : (∑ i, v i • b i) ≠ 0 := fun h => hv (funext
    (Fintype.linearIndependent_iff.mp (b).linearIndependent v h))
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, gram, Matrix.of_apply,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, g.symm x, mul_comm, mul_left_comm,mul_assoc] using g.positive x _ h

lemma sym (i j : ι) : A i j = A j i :=
  ((pos g x).inv.isHermitian.apply j i)

lemma dual (f : Tangent M x → ℝ) (i : ι) :
    g.g x (b i) (sharp g x f) = f (b i) := by
  have hh := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp (pos g x).isUnit)
  have h := congrFun (congrArg (fun B => B.mulVec (fun j => f (b j))) hh) i
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  simp only [sharp,map_sum,map_smul,smul_eq_mul]
  simpa only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using h

lemma gradPair (f : M → ℝ) (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v := by
  conv_lhs => rw [← (b).sum_repr v]
  simp only [gradient,map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul,dual]
  unfold d
  conv_rhs => rw [← (b).sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]

def pull (Y : TangentField M) : E → E :=
  mpullbackWithin 𝓘(ℝ,E) M.model (e).symm Y (range M.model)

lemma pull_base (Y : TangentField M) : pull x Y p = (Y x : E) := by
  unfold pull
  rw [mpullbackWithin_apply, mfderivWithin_extChartAt_symm_inverse_apply]
  change (Y ((e).symm p) : E) = _
  exact congrArg (fun y => (Y y : E)) ((e).left_inv (mem_extChartAt_source x))

lemma pull_pair (Y : TangentField M) (z : E) (hz : z ∈ (e).target) :
    Y ((e).symm z) = (mfderiv M.model 𝓘(ℝ,E) e ((e).symm z)).inverse (pull x Y z) := by
  unfold pull
  erw [mpullbackWithin_apply, ← (isInvertible_mfderiv_extChartAt ((e).map_target hz)).inverse_comp_apply_of_right,
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]

lemma coord_self (v : Tangent M x) : components x x v = (v : E) := by
  unfold components
  rw [mfderiv_extChartAt_self]
  rfl

lemma smooth_ext (v : Tangent M x) : VectorFieldOn M (e).source (extend x v) := by
  intro y hy
  have h := (contMDiffOn_extChartAt (I := M.model) (n := ∞) (x := x)).contMDiffAt
    ((chartAt _ x).open_source.mem_nhds (show y ∈ _ from by rwa [extChartAt_source] at hy))
  exact (((contMDiffAt_vectorSpace_iff_contDiffAt (V := fun _ : E => components x x v)
    (n := ∞)).mpr contDiffAt_const).mpullback_vectorField_preimage h
    (isInvertible_mfderiv_extChartAt hy) (by simp)).contMDiffWithinAt
variable [BoundarylessManifold M.model M]

lemma target : (e).target ∈ 𝓝 p :=
  mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp
    BoundarylessManifold.isInteriorPoint)

lemma chartSmooth {f : M → ℝ} (hf : ScalarOn M univ f) :
    ContDiffAt ℝ 2 (f ∘ (e).symm) p := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact ((hf.contMDiffAt univ_mem).comp _
    ((contMDiffOn_extChartAt_symm (I := M.model) x).contMDiffAt (target x))).of_le
    (by simp)

def matrix (z : E) : Principal M.dim :=
  Matrix.of fun i j => g.g ((e).symm z) (extend x (b i) ((e).symm z))
    (extend x (b j) ((e).symm z))

omit [BoundarylessManifold M.model M] in
lemma ext_base (v : Tangent M x) : extend x v x = v :=
  (isInvertible_mfderiv_extChartAt (I := M.model) (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl

lemma matrix_base : matrix g x p = G := by
  ext i j
  refine (congrArg (fun y => g.g y (extend x (b i) y) (extend x (b j) y))
    ((e).left_inv (mem_extChartAt_source x))).trans ?_
  simp [ext_base,gram]

lemma matrix_diff (i j : ι) : DifferentiableAt ℝ (fun z => matrix g x z i j) p := by
  have h := g.smooth _ (isOpen_extChartAt_source (I := M.model) x) _ _
    (smooth_ext x (b i)) (smooth_ext x (b j))
  have h' := h.contMDiffAt (x := (e).symm p)
    (by rw [extChartAt_to_inv]; exact extChartAt_source_mem_nhds x)
  exact (contMDiffAt_iff_contDiffAt.mp (h'.comp _
    ((contMDiffOn_extChartAt_symm (I := M.model) x).contMDiffAt
    (target x)))).differentiableAt (by simp)

def coeff (i j : ι) (z : E) := (matrix g x z)⁻¹ i j

lemma matDiff : DifferentiableAt ℝ (matrix g x) p := by
  have h : DifferentiableAt ℝ (fun z i j => matrix g x z i j) p :=
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr (matrix_diff g x a)
  have hm : DifferentiableAt ℝ (matrix g x) p :=
    (Matrix.ofLinearEquiv (m := ι) (n := ι) (α := ℝ) ℝ).toContinuousLinearEquiv.differentiableAt.comp _ h
  exact hm

lemma coeff_diff (i j : ι) : DifferentiableAt ℝ (coeff g x i j) p := by
  have hm := matDiff g x
  have hi := hm.inverse (by rw [matrix_base]; exact (pos g x).isUnit)
  simp_rw [← Matrix.nonsing_inv_eq_ringInverse] at hi
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt.comp _ hi

omit [BoundarylessManifold M.model M] in
lemma decomp (Y : TangentField M) (z : E) (hz : z ∈ (e).target) :
    Y ((e).symm z) = ∑ i, pull x Y z i • extend x (b i) ((e).symm z) := by
  rw [pull_pair x Y z hz]
  simp only [extend,coord_self, ← map_smul, ← map_sum]
  congr 1
  exact ((Pi.basisFun ℝ ι).sum_repr (pull x Y z)).symm

omit [BoundarylessManifold M.model M] in
lemma partial_eq {f : M → ℝ} (hf : ScalarOn M univ f) (z : E)
    (hz : z ∈ interior (e).target) (i : ι) :
    d f ((e).symm z) (extend x (b i) ((e).symm z)) =
      fderiv ℝ (f ∘ (e).symm) z (b i) := by
  have hn := mem_interior_iff_mem_nhds.mp hz
  have hr := mem_of_superset hn (extChartAt_target_subset_range x (I := M.model))
  have h := mfderiv_comp z ((hf.contMDiffAt univ_mem).mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).contMDiffAt hn).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds hr] at h
  have he : extend x (b i) ((e).symm z) =
      mfderivWithin 𝓘(ℝ,E) M.model (e).symm (range M.model) z (b i) := by
    unfold extend
    rw [coord_self]
    apply (isInvertible_mfderiv_extChartAt ((e).map_target (interior_subset hz))).inverse_apply_eq.mpr
    exact (DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (interior_subset hz)) (b i)).symm
  rw [he]
  exact (DFunLike.congr_fun h (b i)).symm

/-- In the chart the gradient solves the Gram system with right side df. -/
lemma gradCoord {f : M → ℝ} (hf : ScalarOn M univ f) (i : ι) :
    (fun z => pull x (gradient g f) z i) =ᶠ[𝓝 p]
    fun z => ∑ j, coeff g x i j z * fderiv ℝ (f ∘ (e).symm) z (b j) := by
  have hu : ∀ᶠ z in 𝓝 p, IsUnit (matrix g x z) :=
    (matDiff g x).continuousAt (Units.isOpen.mem_nhds
      (show IsUnit (matrix g x p) by rw [matrix_base]; exact (pos g x).isUnit))
  filter_upwards [hu,interior_mem_nhds.mpr (target x)] with z hz ht
  have hh : (matrix g x z).mulVec (pull x (gradient g f) z) =
      fun j => fderiv ℝ (f ∘ (e).symm) z (b j) := by
    funext j
    rw [← partial_eq x hf z ht j, ← gradPair g,
      decomp x (gradient g f) z (interior_subset ht)]
    simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
  have h := congrArg (fun v => ((matrix g x z)⁻¹).mulVec v) hh
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hz),Matrix.one_mulVec] at h
  exact congrFun h i

lemma pull_ext (v : Tangent M x) :
    pull x (extend x v) =ᶠ[𝓝 p] fun _ => (v : E) := by
  filter_upwards [target x] with z hz
  have h := pull_pair x (extend x v) z hz
  change (mfderiv M.model 𝓘(ℝ,E) e ((e).symm z)).inverse (components x x v) = _ at h
  rw [coord_self] at h
  exact ((isInvertible_mfderiv_extChartAt ((e).map_target hz)).inverse_apply_eq.mp
    h.symm).trans ((isInvertible_mfderiv_extChartAt ((e).map_target hz)).inverse_apply_eq.mp rfl).symm

lemma br (v : Tangent M x) (Y : TangentField M) :
    bracket (extend x v) Y x = (fderiv ℝ (pull x Y) p v : E) := by
  have hr : range M.model ∈ 𝓝 p := mem_of_superset (target x) (extChartAt_target_subset_range x)
  unfold bracket mlieBracket
  rw [mlieBracketWithin_apply, mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  change lieBracketWithin ℝ (pull x (extend x v)) (pull x Y)
    ((e).symm ⁻¹' univ ∩ range M.model) p = _
  rw [preimage_univ,univ_inter,lieBracketWithin, fderivWithin_of_mem_nhds hr,
    fderivWithin_of_mem_nhds hr, (pull_ext x v).fderiv_eq, fderiv_const_apply,
    (pull_ext x v).self_of_nhds]
  simp

def volumeTerm (v : Tangent M x) (i j : ι) :=
  d (fun y => g.g y (extend x (b j) y) (extend x (b i) y)) x v / 2

def commTerm (Y : TangentField M) (i j : ι) :=
  g.g x (b j) (bracket (extend x (b i)) Y x)

omit [BoundarylessManifold M.model M] in
/-- Symmetrization in the trace removes two metric derivatives and one bracket. -/
lemma swapK (Y : TangentField M) (i j : ι) :
    koszul g Y x (b i) (b j) + koszul g Y x (b j) (b i) =
    volumeTerm g x (Y x) i j + commTerm g x Y i j +
    (volumeTerm g x (Y x) j i + commTerm g x Y j i) := by
  have hs (v : Tangent M x) :
      (fun y => g.g y (Y y) (extend x v y)) =
      (fun y => g.g y (extend x v y) (Y y)) := funext fun y => g.symm y _ _
  have hb (U V : TangentField M) : bracket U V x = - bracket V U x :=
    mlieBracket_swap_apply
  unfold koszul volumeTerm commTerm
  dsimp only
  rw [hs,hs,hb Y (extend x (b i)),hb Y (extend x (b j)),
    hb (extend x (b j)) (extend x (b i)),map_neg,map_neg,map_neg]
  ring

omit [BoundarylessManifold M.model M] in
lemma row (v : Tangent M x) (i : ι) :
    (∑ j, A i j * g.g x (b j) v) = (v : E) i := by
  have h : v = ∑ k, (v : E) k • b k := ((Pi.basisFun ℝ ι).sum_repr (v : E)).symm
  have ht := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp (pos g x).isUnit)
  have hh := congrFun (congrArg (fun B => B.mulVec (v : E)) ht) i
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at hh
  conv_lhs => rw [h]
  simpa only [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,gram,
    Matrix.of_apply,mul_comm] using hh

lemma divFormula (Y : TangentField M) : divergence g Y x =
    (∑ i, ∑ j, A i j * volumeTerm g x (Y x) i j) +
    ∑ i, fderiv ℝ (pull x Y) p (b i) i := by
  let K := fun i j => A i j * koszul g Y x (b i) (b j)
  let R := fun i j => A i j * (volumeTerm g x (Y x) i j + commTerm g x Y i j)
  have h (i j : ι) : K i j + K j i = R i j + R j i := by
    unfold K R
    rw [sym g x j i,← mul_add, ← mul_add,swapK]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j)
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f := fun i j => K j i),Finset.sum_comm (f := fun i j => R j i)] at hh
  have hk : (∑ i, ∑ j, K i j) = ∑ i, ∑ j, R i j := by linarith only [hh]
  have hd : divergence g Y x = ∑ i, ∑ j, K i j := by
    unfold divergence traceMetric leviCivita K
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [g.symm,dual]
  rw [hd,hk]
  simp only [R,mul_add,Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold commTerm
  rw [row,br]


lemma gradDeriv {f : M → ℝ} (hf : ScalarOn M univ f) (i : ι) :
    fderiv ℝ (pull x (gradient g f)) p (b i) i =
      ∑ j, (A i j * fderiv ℝ (fderiv ℝ (f ∘ (e).symm)) p (b i) (b j) +
        fderiv ℝ (f ∘ (e).symm) p (b j) * fderiv ℝ (coeff g x i j) p (b i)) := by
  let F := f ∘ (e).symm
  have h : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((chartSmooth x hf).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h' (k : ι) := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (coeff_diff g x k j).hasFDerivAt.mul
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (b j : E) p)))).congr_of_eventuallyEq
        (gradCoord g x hf k)
  have ht := fderiv_pi (fun k => (h' k).differentiableAt)
  erw [ht,ContinuousLinearMap.pi_apply,(h' i).fderiv]
  simp only [sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,
    smul_eq_mul, F]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : coeff g x i j p = A i j := by unfold coeff; rw [matrix_base]
  rw [he]

/-- The first-order terms come from the volume density and the inverse metric. -/
def driftVec : E :=
  (∑ i, ∑ j, A i j • (∑ k, volumeTerm g x (b k) i j •
    (∑ l, A k l • (b l : E)))) +
  ∑ i, ∑ j, fderiv ℝ (coeff g x i j) p (b i) • (b j : E)

lemma base_partial {f : M → ℝ} (hf : ScalarOn M univ f) (i : ι) :
    d f x (b i) = fderiv ℝ (f ∘ (e).symm) p (b i) := by
  refine Eq.trans ?_ (partial_eq x hf p (mem_interior_iff_mem_nhds.mpr (target x)) i)
  refine Eq.trans ?_ (congrArg (fun y => d f y (extend x (b i) y))
    ((e).left_inv (mem_extChartAt_source x))).symm
  rw [ext_base]

/-- The coordinate expression of the intrinsic scalar Laplacian. -/
lemma formula {f : M → ℝ} (hf : ScalarOn M univ f) :
    laplacian g f x = fderiv ℝ (f ∘ (e).symm) p (driftVec g x) +
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (f ∘ (e).symm)) p (b i) (b j) := by
  unfold laplacian
  rw [divFormula]
  simp_rw [gradDeriv g x hf]
  simp only [Finset.sum_add_distrib,driftVec,map_add,map_sum,map_smul,smul_eq_mul]
  rw [add_comm (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (f ∘ (e).symm)) p (b i) (b j)),
    ← add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold gradient sharp volumeTerm
    simp_rw [base_partial x hf]
    simp only [d,map_sum,map_smul,smul_eq_mul,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

open private Factors factor swapFactors from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

omit [BoundarylessManifold M.model M] in
lemma contractPi {m : ℕ} {W : Fin m → Coord M.dim} (h : Factors A W)
    (H : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ i, ∑ j, A i j * H (b i) (b j)) = ∑ k, H (W k).ofLp (W k).ofLp := by
  rw [swapFactors h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv : (W k).ofLp = ∑ i, W k i • (b i : E) :=
    ((Pi.basisFun ℝ ι).sum_repr (W k).ofLp).symm
  conv_rhs => rw [hv]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

def ray (v : E) (r : ℝ) : E := p + r • v
omit [BoundarylessManifold M.model M] in
lemma rayZero (v : E) : ray x v 0 = p := by simp [ray]
omit [BoundarylessManifold M.model M] in
lemma rayD (v : E) (r : ℝ) : HasDerivAt (ray x v) v r := by
  simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const v).const_add p)

omit [BoundarylessManifold M.model M] in
lemma rayJet {F : E → ℝ} (hf : ContDiffAt ℝ 2 F p) (v : E) :
    (∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ (F ∘ ray x v) r) ∧
    deriv (F ∘ ray x v) 0 = fderiv ℝ F p v ∧
    HasDerivAt (deriv (F ∘ ray x v)) (fderiv ℝ (fderiv ℝ F) p v v) 0 := by
  have hv : Tendsto (ray x v) (𝓝 0) (𝓝 p) := by
    simpa only [rayZero] using (rayD x v 0).continuousAt.tendsto
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt (F ∘ ray x v) (fderiv ℝ F (ray x v r) v) r := by
    filter_upwards [hv.eventually (hf.eventually (by norm_num))] with r hr
    exact (hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (rayD x v r)
  refine ⟨hd.mono (fun _ h => h.differentiableAt),by simpa [rayZero] using hd.self_of_nhds.deriv,?_⟩
  have hh : DifferentiableAt ℝ (fderiv ℝ F) (ray x v 0) := by
    rw [rayZero]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh' := (hh.hasFDerivAt.comp_hasDerivAt 0 (rayD x v 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  apply HasDerivAt.congr_of_eventuallyEq _ (show deriv (F ∘ ray x v) =ᶠ[𝓝 0]
    fun r => fderiv ℝ F (ray x v r) v from hd.mono fun _ h => h.deriv)
  simpa [rayZero] using hh'

/-- One frozen system realizes div grad simultaneously on all smooth functions. -/
theorem directions : ∃ D : Directions M x, ∀ f : M → ℝ, ScalarOn M univ f →
    Regular D f ∧ L D f = laplacian g f x := by
  obtain ⟨m,W,hW⟩ := factor (pos g x).inv.posSemidef
  have start (v : E) : ((e).symm ∘ ray x v) 0 = x := by
    rw [Function.comp_apply,rayZero]
    exact (e).left_inv (mem_extChartAt_source x)
  have hc (v : E) : ContinuousAt ((e).symm ∘ ray x v) 0 :=
    ContinuousAt.comp (by rw [rayZero]; exact continuousAt_extChartAt_symm x)
      (rayD x v 0).continuousAt
  refine ⟨⟨m,fun k => (e).symm ∘ ray x (W k).ofLp,(e).symm ∘ ray x (driftVec g x),
    fun k => start _, start _, fun k => hc _,hc _⟩,fun f hf => ?_⟩
  have hj := rayJet x (chartSmooth x hf)
  refine ⟨⟨(hj (driftVec g x)).1.self_of_nhds,fun i =>
    ⟨(hj (W i).ofLp).1,(hj (W i).ofLp).2.2.differentiableAt⟩⟩,?_⟩
  let F := f ∘ (e).symm
  change deriv (F ∘ ray x (driftVec g x)) 0 +
    (∑ i, deriv (deriv (F ∘ ray x (W i).ofLp)) 0) = _
  unfold F
  rw [formula g x hf,contractPi g x hW,(hj _).2.1]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (hj (W i).ofLp).2.2.deriv)

end LocalMetric

theorem metricBernsteinStep : metricBernsteinStepSpec := by
  intro δ B C E hd hC
  obtain ⟨R,step⟩ := bernsteinStep δ B C E hd hC
  refine ⟨R,?_⟩
  intro M closed g u v a b len cu cv nn evol
  let : CompactSpace M := closed.1
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty closed.2
  choose D hD using fun t x => LocalMetric.directions (g t) x
  apply step D u v a b len cu cv nn
  intro t ht x
  obtain ⟨hu,hv,h⟩ := evol t ht x
  obtain ⟨ru,lu⟩ := hD t x (u t) hu
  obtain ⟨rv,lv⟩ := hD t x (v t) hv
  rw [lu,lv]
  exact ⟨ru,rv,h⟩

theorem metricBernstein : metricBernsteinSpec := by
  intro M closed T g y hc hs hn h0 he
  let : CompactSpace M := closed.1
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty closed.2
  choose D hD using fun t x => LocalMetric.directions (g t) x
  apply bernstein T D y hc hn h0
  intro m s hpos hT low
  obtain ⟨C,hC,h⟩ := he m s hpos hT low
  refine ⟨C,hC,fun t ht x => ?_⟩
  obtain ⟨hr,hl⟩ := hD t x (y m t) (hs m t ⟨hpos.trans_lt ht.1,ht.2⟩)
  rw [hl]
  exact ⟨hr,h t ht x⟩

end IndexGeometry.GEO12.Parabolic
