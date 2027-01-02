import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DyadicClosure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace IndexGeometry.AN10.Dyadic
open Star.Spec Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder ENNReal
set_option maxHeartbeats 1200000

private theorem gns (A : Type) [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (h : TraceData.Spec.IsTracialState A τ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] Operator H) (Ω : H),
      DenseRange (fun a => π a Ω) ∧ ‖Ω‖ = 1 ∧ (∀ a, τ a = ⟪Ω, π a Ω⟫_ℂ) := by
  obtain ⟨H, _, _, _, p, Ω, _, hd, he, hn, _, _⟩ := C03.Gns.existence A τ h.1.1
  change DenseRange (fun a => p a Ω) at hd
  have hp : p 1 = 1 := by
    ext x
    apply congrFun (hd.equalizer (p 1).continuous (continuous_id) ?_) x
    funext b
    change (p 1 * p b) Ω = p b Ω
    rw [← map_mul, one_mul]
  let π : A →⋆ₐ[ℂ] Operator H :=
    { p with
      map_one' := hp
      commutes' := fun z => by change p (algebraMap ℂ A z) = _; rw [Algebra.algebraMap_eq_smul_one, map_smul, hp,
        Algebra.algebraMap_eq_smul_one] }
  rw [h.1.2] at hn
  exact ⟨H, _, _, _, π, Ω, hd, by nlinarith [norm_nonneg Ω], he⟩

section
variable {A : Type} [CStarAlgebra A]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] Operator H) (Ω : H)

private lemma square (x : Operator H) :
    ⟪Ω, (star x * x) Ω⟫_ℂ = ⟪x Ω, x Ω⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right x Ω (x Ω)

/- Traciality gives equal orbit norms for b and b*. Taking adjoints then
reduces boundedness of right multiplication to the left action. -/
private lemma rightAction (hd : DenseRange (fun a => π a Ω))
    (ht : ∀ a b, ⟪Ω, π (a*b) Ω⟫_ℂ = ⟪Ω, π (b*a) Ω⟫_ℂ) (a : A) :
    ∃ r : Operator H, (∀ b, r (π b Ω) = π (b*a) Ω) ∧ r ∈ Set.centralizer (Set.range π) := by
  let e : A →ₗ[ℂ] H :=
    { toFun := fun b => π b Ω
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let f := e.comp (LinearMap.mulRight ℂ a)
  have hs (b : A) : ‖π b Ω‖ = ‖π (star b) Ω‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← square, ← square Ω (π (star b)), ← map_star, ← map_star, ← map_mul, ← map_mul,
      star_star, ht]
  have hb : ∃ C, ∀ b, ‖f b‖ ≤ C * ‖e b‖ := by
    refine ⟨‖π (star a)‖, fun b => ?_⟩
    change ‖π (b*a) Ω‖ ≤ _ * ‖π b Ω‖
    rw [hs (b*a), star_mul, map_mul, hs b]
    exact (π (star a)).le_opNorm _
  let r := f.extendOfNorm e
  have hr (b : A) : r (π b Ω) = π (b*a) Ω := LinearMap.extendOfNorm_eq hd hb b
  refine ⟨r, hr, Set.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨b, rfl⟩
  ext x
  apply congrFun (hd.equalizer (π b * r).continuous (r * π b).continuous ?_) x
  funext c
  change π b (r (π c Ω)) = r (π b (π c Ω))
  rw [hr, ← mul_apply_eq_comp, ← map_mul,
    ← mul_apply_eq_comp (π b) (π c), ← map_mul, hr, mul_assoc]

end

private lemma stages {B : Type} [CStarAlgebra B] (j : ∀ n, Mat n →⋆ₐ[ℂ] B)
    (hj : ∀ n x, j (n+1) (step n x) = j n x) :
    ((⨆ n, (j n).range : StarSubalgebra ℂ B) : Set B) = ⋃ n, Set.range (j n) := by
  have h : Monotone (fun n => (j n).range) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨step n a, hj n a⟩
  exact StarSubalgebra.coe_iSup_of_directed h.directed_le

private lemma stageFaithful {B : Type} [CStarAlgebra B] (n : ℕ) (j : Mat n →⋆ₐ[ℂ] B)
    (t : B → ℂ) (ht : t 0 = 0) (hj : ∀ x, t (j x) = normalized n x) :
    Function.Injective j := by
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  have h := hj (star x * x)
  rw [map_mul, map_star, hx, mul_zero, ht, normalized, eq_comm, div_eq_zero_iff] at h
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (h.resolve_right (by simp))

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Ω : H) (R : StarSubalgebra ℂ (Operator H))

private def vec : R →L[ℂ] ℂ :=
  (innerSL ℂ Ω).comp ((ContinuousLinearMap.apply ℂ H Ω).comp
    (R.subtype.toAlgHom.toLinearMap.mkContinuous 1 (by intro x; rw [one_mul]; exact le_rfl)))

private lemma vecNorm (hu : ‖Ω‖ = 1) : ‖vec Ω R‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖⟪Ω, x.val Ω⟫_ℂ‖ ≤ 1 * ‖x.val‖
    simpa [hu] using (norm_inner_le_norm Ω (x.val Ω)).trans
      (mul_le_mul_of_nonneg_left (x.val.le_opNorm Ω) (norm_nonneg Ω))
  · have h := (vec Ω R).le_opNorm 1
    change ‖⟪Ω, Ω⟫_ℂ‖ ≤ _ * ‖(1 : Operator H)‖ at h
    let : Nontrivial H := ⟨Ω, 0, by intro e; simp [e] at hu⟩
    simpa [inner_self_eq_norm_sq_to_K, hu] using h

private lemma vecNormal : C05.Spec.isNormalFunctional H R (vec Ω R).toLinearMap := by
  let u : C05.Spec.Vectors H := lp.single 2 0 Ω
  letI : TopologicalSpace (Operator H) := C05.Spec.ultraweak H
  letI : TopologicalSpace R := .induced Subtype.val (C05.Spec.ultraweak H)
  have hc : Continuous (fun x : R => ∑' j, ⟪u j, x.val (u j)⟫_ℂ) := by
    have h₁ : @Continuous R (Operator H) _ (C05.Spec.ultraweak H) Subtype.val := continuous_induced_dom
    have h₂ : @Continuous (Operator H) _ (C05.Spec.ultraweak H) _ (fun (T : Operator H) (p : C05.Spec.Vectors H × C05.Spec.Vectors H) => ∑' j, ⟪p.2 j, T (p.1 j)⟫_ℂ) := continuous_induced_dom
    exact (continuous_apply (u,u)).comp (h₂.comp h₁)
  apply hc.congr
  intro x
  change (∑' j, ⟪u j, x.val (u j)⟫_ℂ) = ⟪Ω, x.val Ω⟫_ℂ
  rw [tsum_eq_single 0]
  · simp [u]
  · intro j hj
    simp [u, Pi.single_eq_of_ne hj]

private lemma traceExtend (s : Set (Operator H))
    (ht : ∀ x ∈ s, ∀ y ∈ s, ⟪Ω, (x*y) Ω⟫_ℂ = ⟪Ω, (y*x) Ω⟫_ℂ) :
    ∀ x ∈ @closure _ (C05.Spec.wot H) s, ∀ y ∈ @closure _ (C05.Spec.wot H) s,
      ⟪Ω, (x*y) Ω⟫_ℂ = ⟪Ω, (y*x) Ω⟫_ℂ := by
  letI : TopologicalSpace (Operator H) := C05.Spec.wot H
  have hc : Continuous (fun x : Operator H => ⟪Ω, x Ω⟫_ℂ) := by
    have h : Continuous (fun (T : Operator H) (p : H × H) => ⟪p.2, T p.1⟫_ℂ) := continuous_induced_dom
    exact (continuous_apply (Ω,Ω)).comp h
  have he (x : Operator H) (h : ∀ y ∈ s, ⟪Ω, (x*y) Ω⟫_ℂ = ⟪Ω, (y*x) Ω⟫_ℂ) :
      ∀ y ∈ closure s, ⟪Ω, (x*y) Ω⟫_ℂ = ⟪Ω, (y*x) Ω⟫_ℂ := by
    obtain ⟨hl,hr⟩ := (C05.fixedContinuity H).2.2 x (C05.Spec.wot H) (by simp)
    exact fun _ hy => closure_minimal (fun y hy => h y hy)
      (isClosed_eq (hc.comp hl) (hc.comp hr)) hy
  exact fun x hx y hy => (he y (fun z hz => (he z (ht z hz) y hy).symm) x hx).symm
end

theorem closureResult : Spec.closureResult := by
  intro A _ i τ h
  obtain ⟨H, _, _, _, π, Ω, hd, hu, hv⟩ := gns A τ h.state
  let j := fun n => π.comp (i n)
  let U := ⨆ n, (j n).range
  have hU : (U : Set (Operator H)) = ⋃ n, Set.range (j n) :=
    stages j (fun n a => congrArg π (h.compat n a))
  have hc : Set.centralizer (Set.range π) = Set.centralizer (U : Set (Operator H)) := by
    apply Set.Subset.antisymm
    · apply Set.centralizer_subset
      rw [hU]
      exact Set.iUnion_subset fun n _ ⟨a, ha⟩ => ⟨i n a, ha⟩
    intro r hr
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨a, rfl⟩
    have hp : Continuous π := (π.toAlgHom.toLinearMap.mkContinuous 1 (by
      intro x; rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π x)).continuous
    refine closure_minimal (s := ⋃ n, Set.range (i n)) (t := {b | π b * r = r * π b})
      ?_ (isClosed_eq (hp.mul continuous_const) (continuous_const.mul hp)) (h.dense a)
    intro b hb
    obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp hb
    apply Set.mem_centralizer_iff.mp hr
    rw [hU]
    exact Set.mem_iUnion.mpr ⟨n, x, rfl⟩
  obtain ⟨S, hs, _⟩ := C05.commutant_vonNeumann H (U : Set (Operator H))
    (fun _ hx => U.star_mem' hx)
  obtain ⟨R, hr, hvn⟩ := C05.commutant_vonNeumann H (S : Set (Operator H))
    (fun _ hx => S.star_mem' hx)
  rw [hs, ← hc] at hr
  have htr (a b : A) : ⟪Ω, π (a*b) Ω⟫_ℂ = ⟪Ω, π (b*a) Ω⟫_ℂ := by
    rw [← hv, ← hv, h.state.2]
  have right (a : A) : ∃ r : Operator H, (∀ b, r (π b Ω) = π (b*a) Ω) ∧
      ∀ x : R, Commute r x.val := by
    obtain ⟨r, he, hm⟩ := rightAction π Ω hd htr a
    refine ⟨r, he, fun x => ?_⟩
    have hx : x.val ∈ (R : Set (Operator H)) := x.property
    rw [hr] at hx
    exact Set.mem_centralizer_iff.mp hx r hm
  have sep (x : R) (hx : x.val Ω = 0) : x = 0 := by
    apply Subtype.ext
    ext y
    apply congrFun (hd.equalizer x.val.continuous (0 : Operator H).continuous ?_) y
    funext a
    obtain ⟨r, he, hm⟩ := right a
    have ha := he 1
    rw [one_mul, map_one] at ha
    change r Ω = π a Ω at ha
    change x.val (π a Ω) = 0
    rw [← ha, ← mul_apply_eq_comp, ← (hm x).eq, mul_apply_eq_comp, hx, map_zero]
  refine ⟨H, _, _, _, π, Ω, R, vec Ω R, hd, hu, hv, hvn, hr, ?_, ?_, right, sep,
    fun x => rfl, vecNormal Ω R, vecNorm Ω R hu, ?_, ?_, ?_⟩
  · rw [hr, hc, (C05.double_commutant H U).1, hU]
  · intro n
    exact stageFaithful n (j n) (fun T => ⟪Ω, T Ω⟫_ℂ) (by simp)
      (fun x => (hv (i n x)).symm.trans (h.finite n x))
  · intro x
    change 0 ≤ ⟪Ω, (star x.val * x.val) Ω⟫_ℂ
    rw [square, inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (x.val Ω))) 2
  · intro x hx
    change ⟪Ω, (star x.val * x.val) Ω⟫_ℂ = 0 at hx
    rw [square, inner_self_eq_zero] at hx
    exact sep x hx
  · have hw : (R : Set (Operator H)) = @closure _ (C05.Spec.wot H) (Set.range π) :=
      hr.trans ((C05.double_commutant H π.range).1.trans (C05.double_commutant H π.range).2)
    have ht := traceExtend Ω (Set.range π) (by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      rw [← map_mul, ← map_mul, htr])
    rw [← hw] at ht
    exact fun x y => ht x.val x.property y.val y.property

private def nextMap (n : ℕ) : Mat n →⋆ₐ[ℂ] Mat (n+1) where
  toFun := step n
  map_zero' := by simp [step]
  map_one' := by
    unfold step
    rw [Matrix.one_kronecker_one, ← Matrix.coe_reindexAlgEquiv ℂ, map_one]
  map_add' := by
    intros
    simp only [step, Matrix.add_kronecker, ← Matrix.coe_reindexAlgEquiv ℂ, map_add]
  map_mul' := by
    intros
    simp only [step, ← Matrix.coe_reindexAlgEquiv ℂ]
    rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  commutes' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [step, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      ← Matrix.coe_reindexAlgEquiv ℂ, map_smul, map_one]
  map_star' := by
    intro x
    simp only [step, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private lemma stepTrace (n : ℕ) (x : Mat n) :
    normalized (n+1) (nextMap n x) = normalized n x := by
  have he (y : Matrix (Fin (2^n) × Fin 2) (Fin (2^n) × Fin 2) ℂ) :
      (Matrix.reindex (indices n) (indices n) y).trace = y.trace :=
    (indices n).symm.sum_comp (fun i => y i i)
  change normalized (n+1) (step n x) = _
  rw [normalized, step, he, Matrix.trace_kronecker, Matrix.trace_one, normalized]
  simp [pow_succ, mul_div_mul_right]

private lemma traceBound (n : ℕ) (x : Mat n) : ‖normalized n x‖ ≤ ‖x‖ := by
  have hb (i : Fin (2^n)) : ‖x i i‖ ≤ ‖x‖ := by
    let v := EuclideanSpace.single i (1 : ℂ)
    have he := (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (x.mulVec v)) i).trans
      (Matrix.l2_opNorm_mulVec x v)
    change ‖x.mulVec v i‖ ≤ _ at he
    simpa [v, EuclideanSpace.single, Matrix.mulVec, dotProduct, PiLp.single_apply] using he
  rw [normalized, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ i, ‖x i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (2^n), ‖x‖ := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp [mul_comm]

/- A matrix determines a bounded sequence of its successive amplifications,
with zeros before its own stage. The ultralimit trace ignores finite prefixes.
In its cyclic representation, eventually equal sequences act identically. -/
private abbrev SeqAlg := lp Mat ∞

local instance seqCStar : CStarAlgebra SeqAlg where

private abbrev UFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

private lemma traceLimit (x : SeqAlg) :
    ∃ z : ℂ, ‖z‖ ≤ ‖x‖ ∧ Tendsto (fun n => normalized n (x n)) UFilter (𝓝 z) := by
  let f := fun n => normalized n (x n)
  obtain ⟨z,hz,hl⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter ℕ)).map f) (by
      apply le_principal_iff.mpr
      change ∀ᶠ n in UFilter, f n ∈ Metric.closedBall (0 : ℂ) ‖x‖
      refine Eventually.of_forall fun n => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (traceBound n (x n)).trans (lp.norm_apply_le_norm (by simp) x n))
  exact ⟨z, by simpa [Metric.mem_closedBall] using hz, hl⟩

private def limitTrace : SeqAlg →L[ℂ] ℂ :=
  let f : SeqAlg →ₗ[ℂ] ℂ :=
    { toFun := fun x => (traceLimit x).choose
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (traceLimit (x+y)).choose_spec.2
        have h := (traceLimit x).choose_spec.2.add (traceLimit y).choose_spec.2
        simpa only [normalized, lp.coeFn_add, Pi.add_apply, Matrix.trace_add, add_div] using h
      map_smul' := by
        intro z x
        apply tendsto_nhds_unique (traceLimit (z • x)).choose_spec.2
        have h := (traceLimit x).choose_spec.2.const_smul z
        simpa only [normalized, lp.coeFn_smul, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul,
          RingHom.id_apply, mul_div_assoc] using h }
  f.mkContinuous 1 (by intro x; rw [one_mul]; exact (traceLimit x).choose_spec.1)

private lemma limitTrace_spec (x : SeqAlg) :
    Tendsto (fun n => normalized n (x n)) UFilter (𝓝 (limitTrace x)) :=
  (traceLimit x).choose_spec.2

private lemma limitTrace_eventual (x : SeqAlg) (c : ℂ)
    (h : ∀ᶠ n in atTop, normalized n (x n) = c) : limitTrace x = c :=
  tendsto_nhds_unique (limitTrace_spec x)
    (tendsto_const_nhds.congr' ((h.mono fun _ he => he.symm).filter_mono (Ultrafilter.of_le _)))

private lemma limitTrace_state : TraceData.Spec.IsTracialState SeqAlg limitTrace := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    apply isClosed_le continuous_const continuous_id |>.mem_of_tendsto
      (limitTrace_spec (star x * x))
    refine Eventually.of_forall fun n => ?_
    change 0 ≤ (star (x n) * x n).trace / (2:ℂ)^n
    have hp := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (x n)).trace_nonneg
    rw [show (2:ℂ)^n = ((2:ℝ)^n : ℝ) by simp, Complex.nonneg_iff,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_nonneg hp.1 (by positivity), by rw [Matrix.star_eq_conjTranspose, ← hp.2, zero_div]⟩
  · apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact (traceLimit x).choose_spec.1
    · have he : limitTrace 1 = 1 := by
        apply limitTrace_eventual
        refine Eventually.of_forall fun n => ?_
        change normalized n 1 = 1
        simp [normalized]
      simpa [he] using limitTrace.le_opNorm 1
  · intro x y
    refine tendsto_nhds_unique (limitTrace_spec (x*y)) ((limitTrace_spec (y*x)).congr ?_)
    intro n
    change (y n * x n).trace / _ = (x n * y n).trace / _
    rw [Matrix.trace_mul_comm]

private def liftMap {n m : ℕ} (h : n ≤ m) : Mat n →⋆ₐ[ℂ] Mat m :=
  Nat.leRecOn (C := fun k => Mat n →⋆ₐ[ℂ] Mat k) h
    (fun {k} f => (nextMap k).comp f) (StarAlgHom.id ℂ (Mat n))

private lemma liftTrace {n m : ℕ} (h : n ≤ m) (x : Mat n) :
    normalized m (liftMap h x) = normalized n x := by
  induction h with
  | refl => simp [liftMap, Nat.leRecOn_self]
  | @step m h ih =>
    unfold liftMap at *
    rw [Nat.leRecOn_succ h, StarAlgHom.comp_apply, stepTrace, ih]

private lemma liftCompat {n m : ℕ} (h : n+1 ≤ m) (x : Mat n) :
    liftMap h (step n x) = liftMap (Nat.le_of_succ_le h) x := by
  induction h with
  | refl =>
    unfold liftMap
    rw [Nat.leRecOn_self, Nat.leRecOn_succ']
    rfl
  | @step m h ih =>
    unfold liftMap at *
    rw [Nat.leRecOn_succ h, Nat.leRecOn_succ (Nat.le_of_succ_le h),
      StarAlgHom.comp_apply, StarAlgHom.comp_apply, ih]

private def tailSeq (n : ℕ) (x : Mat n) : SeqAlg :=
  ⟨fun m => if h : n ≤ m then liftMap h x else 0, by
    apply memℓp_infty_iff.mpr
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split
    · exact NonUnitalStarAlgHom.norm_apply_le _ _
    · simp⟩

private lemma tail_apply {n m : ℕ} (x : Mat n) (h : n ≤ m) :
    tailSeq n x m = liftMap h x := dite_eq_left h

private lemma tail_trace (n : ℕ) (x : Mat n) : limitTrace (tailSeq n x) = normalized n x := by
  apply limitTrace_eventual
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [tail_apply x hm, liftTrace]

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : SeqAlg →⋆ₐ[ℂ] Operator H) (Ω : H)
  (hd : DenseRange (fun a => π a Ω)) (hv : ∀ a, limitTrace a = ⟪Ω, π a Ω⟫_ℂ)
include hd hv in
private lemma eventualEq {x y : SeqAlg} (h : ∀ᶠ m in atTop, x m = y m) : π x = π y := by
  ext v
  apply congrFun (hd.equalizer (π x).continuous (π y).continuous ?_) v
  funext b
  let a := (x-y)*b
  have he : limitTrace (star a * a) = 0 := by
    apply limitTrace_eventual
    filter_upwards [h] with m hm
    change normalized m (star ((x m - y m)*b m) * ((x m - y m)*b m)) = 0
    simp [hm, normalized]
  rw [hv, map_mul, map_star, square, inner_self_eq_zero] at he
  unfold a at he
  rw [map_mul, map_sub, mul_apply_eq_comp, sub_apply, sub_eq_zero] at he
  exact he

private def imageMap (h : ∀ {x y : SeqAlg}, (∀ᶠ m in atTop, x m = y m) → π x = π y)
    (n : ℕ) : Mat n →⋆ₐ[ℂ] Operator H where
  toFun := fun x => π (tailSeq n x)
  map_zero' := by
    rw [← map_zero π]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [tail_apply _ hm, map_zero]; rfl
  map_one' := by
    rw [← map_one π]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [tail_apply _ hm, map_one]; rfl
  map_add' := by
    intro x y
    rw [← map_add]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    change tailSeq n (x+y) m = tailSeq n x m + tailSeq n y m
    rw [tail_apply _ hm, tail_apply _ hm, tail_apply _ hm, map_add]
  map_mul' := by
    intro x y
    rw [← map_mul]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    change tailSeq n (x*y) m = tailSeq n x m * tailSeq n y m
    rw [tail_apply _ hm, tail_apply _ hm, tail_apply _ hm, map_mul]
  commutes' := by
    intro z
    rw [← AlgHomClass.commutes π z]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [tail_apply _ hm, AlgHomClass.commutes]
    rfl
  map_star' := by
    intro x
    rw [← map_star]
    apply h
    filter_upwards [eventually_ge_atTop n] with m hm
    change tailSeq n (star x) m = star (tailSeq n x m)
    rw [tail_apply _ hm, tail_apply _ hm, map_star]

end

theorem build : Spec.build := by
  obtain ⟨H, _, _, _, π, Ω, hd, hu, hv⟩ := gns SeqAlg limitTrace limitTrace_state
  let j := imageMap π (eventualEq π Ω hd hv)
  have hj (n : ℕ) (x : Mat n) : j (n+1) (step n x) = j n x := by
    change π (tailSeq (n+1) (step n x)) = π (tailSeq n x)
    apply eventualEq π Ω hd hv
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    rw [tail_apply _ hm, tail_apply _ (Nat.le_of_succ_le hm), liftCompat]
  let U := ⨆ n, (j n).range
  let A := U.topologicalClosure
  have hA : IsClosed (A : Set (Operator H)) := U.isClosed_topologicalClosure
  have hm (n : ℕ) (x : Mat n) : j n x ∈ A :=
    U.le_topologicalClosure ((le_iSup (fun k => (j k).range) n :
      (j n).range ≤ U) (show j n x ∈ (j n).range from ⟨x,rfl⟩))
  let i := fun n => (j n).codRestrict A (hm n)
  have hf (n : ℕ) (x : Mat n) : vec Ω A (i n x) = normalized n x :=
    (hv (tailSeq n x)).symm.trans (tail_trace n x)
  have hdense : Dense (⋃ n, Set.range (i n)) := by
    intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    apply closure_mono _ (show x.val ∈ closure (U : Set (Operator H)) from x.property)
    rw [show (U : Set (Operator H)) = _ from stages j hj]
    intro y hy
    obtain ⟨n,z,rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨i n z, Set.mem_iUnion.mpr ⟨n,z,rfl⟩, rfl⟩
  refine ⟨A, inferInstance, i, vec Ω A, fun n => NonUnitalStarAlgHom.isometry _
    (stageFaithful n (i n) (vec Ω A) (map_zero _) (hf n)), fun n x => Subtype.ext (hj n x),
    hdense, ⟨⟨?_, vecNorm Ω A hu⟩, ?_⟩, hf⟩
  · intro x
    change 0 ≤ ⟪Ω, (star x.val * x.val) Ω⟫_ℂ
    rw [square, inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (x.val Ω))) 2
  · have hsub : U ≤ π.range := by
      apply iSup_le
      intro n y hy
      obtain ⟨z,rfl⟩ := hy
      exact ⟨tailSeq n z,rfl⟩
    have ht : ∀ x ∈ (π.range : Set (Operator H)), ∀ y ∈ (π.range : Set (Operator H)),
        ⟪Ω, (x*y) Ω⟫_ℂ = ⟪Ω, (y*x) Ω⟫_ℂ := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      change ⟪Ω, (π a * π b) Ω⟫_ℂ = ⟪Ω, (π b * π a) Ω⟫_ℂ
      rw [← map_mul, ← map_mul, ← hv, ← hv, limitTrace_state.2]
    have incl : (A : Set (Operator H)) ⊆ @closure _ (C05.Spec.wot H) (π.range : Set (Operator H)) := by
      rw [← (C05.double_commutant H π.range).2, ← (C05.double_commutant H π.range).1]
      apply closure_minimal (Set.Subset.trans hsub Set.subset_centralizer_centralizer)
      exact Set.isClosed_centralizer _
    exact fun x y => traceExtend Ω _ ht x.val (incl x.property) y.val (incl y.property)

end IndexGeometry.AN10.Dyadic
