import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Measure.OpenPos
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSmoothEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDParallelAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDFamilyBootstrap
import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge Filter
set_option maxHeartbeats 1000000

section
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Inverting TQ on the range of T only requires the two smooth splittings. -/
theorem normalizedInverse (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V)
    (last : ∀ z, ∃ b, Q (z - T b) = 0)
    (middle : ∀ b, ∃ z, T (Q z) = T b)
    (exact_zero : ∀ b, Q (T b) = 0 → T b = 0)
    (coexact_zero : ∀ z, T (Q z) = 0 → Q z = 0) :
    ∃ R : W →ₗ[ℝ] W, ((∀ z, R z ∈ LinearMap.range T) ∧ (∀ z, Q z = 0 → R z = 0) ∧
      ∀ z, Q (z - T (Q (R z))) = 0) ∧ ∀ b, T (Q (R (T b))) = T b := by
  have ex (z : W) : ∃ x ∈ LinearMap.range T, Q (z - T (Q x)) = 0 := by
    obtain ⟨b,hb⟩ := last z
    obtain ⟨y,hy⟩ := middle b
    obtain ⟨c,hc⟩ := last y
    rw [map_sub,sub_eq_zero] at hc
    exact ⟨T c, ⟨c,rfl⟩, by rw [← hc,hy,hb]⟩
  choose f hf he using ex
  have unique (z x : W) (hx : x ∈ LinearMap.range T) (h : Q (z - T (Q x)) = 0) :
      f z = x := by
    have e := he z
    rw [map_sub,sub_eq_zero] at h e
    have hz : Q (T (Q (f z - x))) = 0 := by
      rw [map_sub,map_sub,map_sub,← e,← h,sub_self]
    have hq := coexact_zero _ (exact_zero _ hz)
    obtain ⟨b,hb⟩ := (LinearMap.range T).sub_mem (hf z) hx
    apply sub_eq_zero.mp
    rw [← hb] at hq ⊢
    exact exact_zero b hq
  let R : W →ₗ[ℝ] W :=
    { toFun := f
      map_add' := by
        intro x y
        apply unique _ _ ((LinearMap.range T).add_mem (hf x) (hf y))
        rw [map_add,map_add,add_sub_add_comm,map_add,he,he,add_zero]
      map_smul' := by
        intro c x
        apply unique _ _ ((LinearMap.range T).smul_mem c (hf x))
        simp only [map_smul, ← smul_sub, he, smul_zero] }
  refine ⟨R,⟨hf,fun z hz => unique z 0 (Submodule.zero_mem _) (by simp [hz]),he⟩,?_⟩
  intro b
  have h := he (T b)
  rw [← map_sub] at h
  have e := exact_zero _ h
  rw [map_sub,sub_eq_zero] at e
  exact e.symm
end

section
variable {M : Manifold} {r : ℕ}
  {V : Submodule ℝ (Loc M r 1)} {W : Submodule ℝ (Loc M r 2)}

theorem greenOfSplitting (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V)
    (last : ∀ z, ∃ b, Q (z - T b) = 0)
    (middle : ∀ b, ∃ z, T (Q z) = T b)
    (exact_zero : ∀ b, Q (T b) = 0 → T b = 0)
    (coexact_zero : ∀ z, T (Q z) = 0 → Q z = 0) :
    ∃ R, Green T Q R ∧ ∀ b, T (Q (R (T b))) = T b :=
  normalizedInverse T Q last middle exact_zero coexact_zero
end

section
variable {H X Y K : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

lemma quadraticJet (B : X →L[ℝ] X →L[ℝ] Y) :
    HasFDerivAt (fun a => B a a) (0 : X →L[ℝ] Y) 0 := by
  simpa using (B.hasFDerivAt (x := 0)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0 : X))

/-- Solve x + L N(h+x,h+x) = 0 in the ambient space. The equation
itself forces the correction into the range of the inverse. -/
theorem quadraticGraph [CompleteSpace H] [CompleteSpace X]
    (j : H →L[ℝ] X) (L : Y →L[ℝ] X) (N : X →L[ℝ] X →L[ℝ] Y)
    (π : Y →L[ℝ] K) :
    ∃ (x : H → X) (κ : H → K) (r s : ℝ), 0 < r ∧ 0 < s ∧
      x 0 = 0 ∧ HasFDerivAt x (0 : H →L[ℝ] X) 0 ∧ ContDiffOn ℝ ∞ x (Metric.ball 0 r) ∧
      κ 0 = 0 ∧ HasFDerivAt κ (0 : H →L[ℝ] K) 0 ∧ ContDiffOn ℝ ∞ κ (Metric.ball 0 r) ∧
      ∀ h : H, ‖h‖ < r → ‖x h‖ < s ∧ κ h = π (N (j h + x h) (j h + x h)) ∧
        ∀ b : X, ‖b‖ < s → (b + L (N (j h + b) (j h + b)) = 0 ↔ x h = b) := by
  let a : H × X →L[ℝ] X := j.coprod (ContinuousLinearMap.id ℝ X)
  let f : H × X → X := fun v => v.2 + L (N (a v) (a v))
  have hf : ContDiffAt ℝ ω f 0 := by unfold f; fun_prop
  have hd : fderiv ℝ f 0 = ContinuousLinearMap.snd ℝ H X := by
    have h : HasFDerivAt (fun v => N (a v) (a v)) (0 : H × X →L[ℝ] Y) 0 := by
      simpa [Function.comp_def] using
        ((show HasFDerivAt (fun u => N u u) (0 : X →L[ℝ] Y) (a 0) by
          rw [map_zero]; exact quadraticJet N).comp 0 a.hasFDerivAt)
    simpa [f,Function.comp_def,Pi.add_def] using ((ContinuousLinearMap.snd ℝ H X).hasFDerivAt.add
      (L.hasFDerivAt.comp 0 h)).fderiv
  have hi : (fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ H X).IsInvertible := by
    rw [hd, ContinuousLinearMap.snd_comp_inr]
    exact ⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let x := hf.implicitFunction hn hi
  have hx : x 0 = 0 := hf.implicitFunction_apply_self hn hi
  have dx : HasFDerivAt x (0 : H →L[ℝ] X) 0 := by
    have d := (hf.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt
    rw [hd,ContinuousLinearMap.snd_comp_inl,ContinuousLinearMap.comp_zero,neg_zero] at d
    exact d
  have e : ∀ᶠ v : H × X in 𝓝 (0,0), f v = f 0 ↔ x v.1 = v.2 :=
    hf.eventually_apply_eq_iff_implicitFunction hn hi
  obtain ⟨u,hu,v,hv,he⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨s,hs,hsv⟩ := Metric.mem_nhds_iff.mp hv
  have c : ContDiffAt ℝ ω x 0 := hf.contDiffAt_implicitFunction hn hi
  have small : ∀ᶠ h in 𝓝 (0 : H), h ∈ u ∧ ContDiffAt ℝ ω x h ∧ x h ∈ Metric.ball 0 s :=
    (eventually_mem_set.mpr hu).and ((c.eventually (by simp)).and
      (dx.continuousAt.preimage_mem_nhds (by rw [hx]; exact Metric.ball_mem_nhds _ hs)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp small
  have cx : ContDiffOn ℝ ∞ x (Metric.ball 0 r) :=
    fun h hh => ((hr' hh).2.1.of_le (by exact le_top)).contDiffWithinAt
  let b := fun h => j h + x h
  refine ⟨x,fun h => π (N (b h) (b h)),r,s,hr,hs,hx,dx,cx,by simp [b,hx],?_,?_,?_⟩
  · have d : HasFDerivAt b j 0 := by simpa [b,Pi.add_def] using (j.hasFDerivAt.add dx)
    have q : HasFDerivAt (fun u => N u u) (0 : X →L[ℝ] Y) (b 0) := by
      simp only [b,hx,map_zero,add_zero]; exact quadraticJet N
    simpa [Function.comp_def] using π.hasFDerivAt.comp 0 (q.comp 0 d)
  · unfold b; fun_prop
  · intro h hh
    have mem := hr' (show h ∈ Metric.ball 0 r by simpa using hh)
    refine ⟨by simpa using mem.2.2,rfl,?_⟩
    intro z hz
    have eq : f (h,z) = f 0 ↔ x h = z := he (show (h,z) ∈ u ×ˢ v from
      ⟨mem.1,hsv (by simpa using hz)⟩)
    simpa [f,a] using eq
end

section
variable {H X Y K F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- P and π take harmonic coordinates. L is the extended inverse, zero
on harmonic two-forms. The parameter determines a unique small correction. -/
theorem projectedSlice [CompleteSpace H] [CompleteSpace X]
    (j : H →L[ℝ] X) (P : X →L[ℝ] H) (i : K →L[ℝ] Y) (π : Y →L[ℝ] K)
    (S : X →L[ℝ] F) (T : X →L[ℝ] Y) (L : Y →L[ℝ] X) (N : X →L[ℝ] X →L[ℝ] Y)
    (hj : ∀ h, P (j h) = h ∧ S (j h) = 0 ∧ T (j h) = 0)
    (hL : ∀ y, P (L y) = 0 ∧ S (L y) = 0 ∧ T (L y) + i (π y) = y)
    (hT : ∀ b, S b = 0 → L (T b) = b - j (P b)) :
    ∃ (x : H → X) (κ : H → K) (r : ℝ) (U : Set X), 0 < r ∧ IsOpen U ∧ 0 ∈ U ∧
      x 0 = 0 ∧ HasFDerivAt x (0 : H →L[ℝ] X) 0 ∧ ContDiffOn ℝ ∞ x (Metric.ball 0 r) ∧
      κ 0 = 0 ∧ HasFDerivAt κ (0 : H →L[ℝ] K) 0 ∧ ContDiffOn ℝ ∞ κ (Metric.ball 0 r) ∧
      (∀ h, ‖h‖ < r → P (x h) = 0 ∧ S (x h) = 0 ∧
        let b := j h + x h
        b ∈ U ∧ T b + N b b = i (κ h)) ∧
      (∀ b ∈ U, S b = 0 → (L (T b + N b b) = 0 ↔ ∃ h, ‖h‖ < r ∧ j h + x h = b)) ∧
      ∀ (u : H ≃ₗᵢ[ℝ] H) (v : X ≃ₗᵢ[ℝ] X) (w : K ≃ₗᵢ[ℝ] K),
        (∀ h, j (u h) = v (j h)) →
        (∀ b, L (N (v b) (v b)) = v (L (N b b))) →
        (∀ b, π (N (v b) (v b)) = w (π (N b b))) →
        ∀ h, ‖h‖ < r → ‖u h‖ < r ∧ x (u h) = v (x h) ∧ κ (u h) = w (κ h) := by
  obtain ⟨x,κ,r,s,hr,hs,hx,dx,cx,hκ,dκ,cκ,sol⟩ := quadraticGraph j L N π
  let U := {b : X | ‖P b‖ < r} ∩ {b : X | ‖b - j (P b)‖ < s}
  have eq (h : H) (hh : ‖h‖ < r) :
      x h + L (N (j h + x h) (j h + x h)) = 0 :=
    ((sol h hh).2.2 _ (sol h hh).1).mpr rfl
  have px (h : H) (hh : ‖h‖ < r) : P (x h) = 0 ∧ S (x h) = 0 := by
    rw [eq_neg_of_add_eq_zero_left (eq h hh),map_neg,map_neg,(hL _).1,(hL _).2.1,neg_zero,neg_zero]
    exact ⟨rfl,rfl⟩
  refine ⟨x,κ,r,U,hr,IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    (isOpen_lt (by fun_prop) continuous_const),by simp [U,hr,hs],hx,dx,cx,hκ,dκ,cκ,?_,?_,?_⟩
  · intro h hh
    refine ⟨(px h hh).1,(px h hh).2,?_,?_⟩
    · simp [U,(hj h).1,(px h hh).1,hh,(sol h hh).1]
    · rw [map_add,(hj h).2.2,zero_add,(sol h hh).2.1]
      have e := congrArg T (eq h hh)
      rw [map_add,map_zero] at e
      rw [eq_neg_of_add_eq_zero_left e]
      exact neg_add_eq_of_eq_add (hL _).2.2.symm
  · intro b hb sb
    change ‖P b‖ < r ∧ ‖b - j (P b)‖ < s at hb
    rw [map_add,hT b sb]
    constructor
    · intro h
      refine ⟨P b,hb.1,?_⟩
      have e := ((sol (P b) hb.1).2.2 _ hb.2).mp (by simpa only [add_sub_cancel] using h)
      rw [e,add_sub_cancel]
    · rintro ⟨h,hh,rfl⟩
      rw [map_add,(hj h).1,(px h hh).1,add_zero,add_sub_cancel_left]
      exact eq h hh
  · intro u v w hu hv hw h hh
    have small : ‖u h‖ < r := by simpa using hh
    have e : x (u h) = v (x h) := by
      apply ((sol (u h) small).2.2 _ (by simpa using (sol h hh).1)).mp
      rw [hu,← map_add,hv,← map_add,eq h hh,map_zero]
    refine ⟨small,e,?_⟩
    rw [(sol (u h) small).2.1,(sol h hh).2.1,hu,e,← map_add,hw]
end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {P : ChartPartition M} {A : Loc M r 1} {p : ℝ}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

/-- Pass a smooth parametrix estimate to weak solutions by testing
against the smooth transpose. There is no assumption of strong graph
approximation for the weak solution. -/
theorem regularOfParametrix (D : U →ₗ[ℝ] V) (Q : W →ₗ[ℝ] V)
    (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G))
    (R : V × U × W →ₗ[ℝ] V) (C : ℝ) (pos : 0 < C)
    (bound : ∀ b : V × U × W, ‖X.inc (R b)‖ ≤
      C * ‖(E.inc b.1,F.inc b.2.1,Y.inc b.2.2)‖)
    (transpose : ∀ v : V, ∃ (u : U) (z : W), ∀ b : V × U × W,
      X.test v (X.inc (R b)) = E.test v (E.inc b.1) +
        (F.test u (F.inc b.2.1) - E.test (D u) (E.inc b.1)) +
        (Y.test z (Y.inc b.2.2) - E.test (Q z) (E.inc b.1))) :
    Regular g A P p (G := G) D Q := by
  let e := E.inc.prodMap (F.inc.prodMap Y.inc)
  let f := X.inc.comp R
  have dense : DenseRange e := E.dense.prodMap (F.dense.prodMap Y.dense)
  have norm : ∀ b, ‖f b‖ ≤ C * ‖e b‖ := bound
  let L := f.extendOfNorm e
  refine ⟨E,F,Y,X,C,pos,?_⟩
  intro a u z hu hz
  refine ⟨L (a,u,z),?_,(LinearMap.norm_extendOfNorm_apply_le dense C norm (a,u,z)).trans
    (mul_le_mul_of_nonneg_left ?_ pos.le)⟩
  · intro v
    obtain ⟨w,t,ht⟩ := transpose v
    have h (b : E.space.E × F.space.E × Y.space.E) :
        X.test v (L b) = E.test v b.1 + (F.test w b.2.1 - E.test (D w) b.1) +
          (Y.test t b.2.2 - E.test (Q t) b.1) := by
      refine dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) b
      rintro _ ⟨c,rfl⟩
      unfold L
      rw [LinearMap.extendOfNorm_eq dense ⟨C,norm⟩]
      exact ht c
    simpa only [hu,hz,sub_self,add_zero] using h (a,u,z)
  · simp only [Prod.norm_def,max_le_iff]
    exact ⟨by linarith [norm_nonneg u,norm_nonneg z],
      by constructor <;> linarith [norm_nonneg a,norm_nonneg u,norm_nonneg z]⟩
end

section
variable {M : Manifold} {r : ℕ}
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}

theorem greenOfDescent (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (complex : ∀ u, T (D u) = 0)
    (split : LinearMap.ker (S.prod T) ⊔ LinearMap.range (D.coprod Q) = ⊤)
    (last : Descent ⊤ (LinearMap.range T) (LinearMap.ker Q))
    (exact_zero : ∀ b, Q (T b) = 0 → T b = 0)
    (coexact_zero : ∀ z, T (Q z) = 0 → Q z = 0) :
    ∃ R, Green T Q R ∧ ∀ b, T (Q (R (T b))) = T b := by
  apply greenOfSplitting T Q _ _ exact_zero coexact_zero
  · intro z
    obtain ⟨w,hw,_⟩ := last.2.2.2.2.2 z Submodule.mem_top
    obtain ⟨b,hb⟩ := hw
    refine ⟨b,?_⟩
    rw [hb,sub_sub_cancel]
    exact w.property
  · intro b
    have h : b ∈ LinearMap.ker (S.prod T) ⊔ LinearMap.range (D.coprod Q) := by
      rw [split]
      exact Submodule.mem_top
    obtain ⟨a,ha,_,⟨⟨u,z⟩,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    have ht : T a = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp ha)
    change a + (D u + Q z) = b at e
    exact ⟨z,by rw [← e,map_add,map_add,ht,complex,zero_add,zero_add]⟩
end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
  {P : ChartPartition M} {A : Loc M r 1} {p : ℝ}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

set_option maxHeartbeats 3000000 in
/-- Assemble the geometric graph from the linear estimates, multiplication,
stabilizer actions, curvature identity and a parameter regularity lemma.
The regularity input only concerns families already solving the PDE. -/
theorem graphOfAnalysis (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W)
    (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))
    (F : Completion g P G U (lp g P p G))
    (s : X.space.E →L[ℝ] F.space.E) (t : X.space.E →L[ℝ] Y.space.E)
    (L : Y.space.E →L[ℝ] X.space.E) (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E)
    (ext : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (green : ∀ z, L (Y.inc z) = X.inc (Q (R z)))
    (wedgeEq : ∀ b, ∃ z, N (X.inc b) (X.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v)
    (curv : ∀ b, t (X.inc b) + N (X.inc b) (X.inc b) = 0 ↔
      AntiSelfDual B g o dim (A + b.val)) :
    let H := LinearMap.ker T ⊓ LinearMap.ker S
    let K := LinearMap.ker Q
    let J := H.map X.inc
    let I := K.map Y.inc
    CompleteSpace J →
    ∀ (proj : X.space.E →L[ℝ] J) (π : Y.space.E →L[ℝ] I),
    (∀ b, proj b = 0 ↔ ∀ v ∈ H, X.test v b = 0) →
    (∀ z, π z = 0 ↔ ∀ w ∈ K, Y.test w z = 0) →
    (∀ h : J, proj h.val = h) →
    (∀ z, proj (L z) = 0 ∧ s (L z) = 0 ∧ t (L z) + (π z).val = z) →
    (∀ b, s b = 0 → L (t b) = b - (proj b).val) →
    (∀ σ, Stabilizes B A σ →
      ∃ (u : J ≃ₗᵢ[ℝ] J) (v : X.space.E ≃ₗᵢ[ℝ] X.space.E) (w : I ≃ₗᵢ[ℝ] I),
        (∀ h : J, (u h).val = v h.val) ∧
        (∀ b, L (N (v b) (v b)) = v (L (N b b))) ∧
        (∀ b, π (N (v b) (v b)) = w (π (N b b))) ∧
        (∀ a b, X.inc b = v (X.inc a) → Conj B σ a.val b.val) ∧
        (∀ z z' (k : I), Y.inc z = k.val → Y.inc z' = (w k).val → Conj B σ z.val z'.val)) →
    (∀ (O : Set J) (b : J → X.space.E) (k : J → I), IsOpen O →
      ContDiffOn ℝ ∞ b O → ContDiffOn ℝ ∞ k O →
      (∀ h ∈ O, s (b h) = 0 ∧ t (b h) + N (b h) (b h) = (k h).val) →
      ∃ a : J → V, (∀ h ∈ O, X.inc (a h) = b h) ∧
        ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
          let e := extChartAt M.model c
          ContDiffOn ℝ ∞ (fun y : J × Model M =>
            part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
            (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))) →
    Graph B g o dim A P p T S Q R := by
  intro H K J I complete proj π hp hπ hj hL ht act boot
  have harm (h : J) : proj h.val = h ∧ s h.val = 0 ∧ t h.val = 0 := by
    refine ⟨hj h,?_⟩
    obtain ⟨b,hb,e⟩ := h.property
    rw [← e,(ext b).1,(ext b).2,LinearMap.mem_ker.mp hb.1,LinearMap.mem_ker.mp hb.2,
      map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨x,k,d,U',hd,op,zero,x0,dx,cx,k0,dk,ck,sol,uniq,equiv⟩ :=
    projectedSlice J.subtypeL proj I.subtypeL π s t L N harm hL ht
  let O : Set J := Metric.ball 0 d
  have small {h : J} (hh : h ∈ O) : ‖h‖ < d := by simpa [O] using hh
  let b := fun h : J => h.val + x h
  have cb : ContDiffOn ℝ ∞ b O := J.subtypeL.contDiff.contDiffOn.add cx
  obtain ⟨a,ha,smooth⟩ := boot O b k Metric.isOpen_ball cb ck (by
    intro h hh
    exact ⟨by rw [show b h = h.val + x h from rfl,map_add,(harm h).2.1,
      (sol h (small hh)).2.1,add_zero],(sol h (small hh)).2.2.2⟩)
  refine ⟨X,Y,F,s,t,L,N,ext,green,wedgeEq,?_,?_,O,U',a,k,Metric.isOpen_ball,
    Metric.mem_ball_self hd,op,zero,?_⟩
  · intro z
    refine ⟨⟨(hL z).2.1,(hp _).mp (hL z).1⟩,?_⟩
    rw [← hπ]
    constructor
    · intro e
      simpa [e] using (hL z).2.2
    · intro e
      apply Subtype.ext
      exact add_left_cancel (show t (L z) + (π z).val = t (L z) + 0 by rw [(hL z).2.2,e,add_zero])
  · intro y hy
    rw [ht y hy.1,(hp y).mpr hy.2]
    simp
  · have ex : Set.EqOn (fun h : J => X.inc (a h) - h.val) x O := by
      intro h hh
      change X.inc (a h) - h.val = x h
      rw [ha h hh]
      exact add_sub_cancel_left _ _
    have mem : (0 : J) ∈ O := Metric.mem_ball_self hd
    refine ⟨cx.congr ex,(ex mem).trans x0,dx.congr_of_eventuallyEq
      (ex.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds mem)),ck,k0,dk,?_,?_,?_,smooth⟩
    · intro h hh
      obtain ⟨ph,sh,uh,eh⟩ := sol h (small hh)
      refine ⟨?_,by rw [ha h hh]; exact uh,by rw [ha h hh]; exact eh,?_⟩
      · rw [ex hh]
        exact ⟨sh,(hp _).mp ph⟩
      · rw [← curv,ha h hh]
        change k h = 0 ↔ t (h.val + x h) + N (h.val + x h) (h.val + x h) = 0
        change t (h.val + x h) + N (h.val + x h) (h.val + x h) = (k h).val at eh
        rw [eh]
        exact ⟨fun e => by rw [e]; rfl,fun e => Subtype.ext e⟩
    · intro y hy sy
      rw [uniq y hy sy]
      constructor
      · rintro ⟨h,hh,e⟩
        have m : h ∈ O := by simpa [O] using hh
        exact ⟨h,m,(ha h m).trans e⟩
      · rintro ⟨h,hh,e⟩
        exact ⟨h,small hh,(ha h hh).symm.trans e⟩
    · intro σ hσ h hh y ey
      obtain ⟨u,v,w,hu,hv,hw,cv,cw⟩ := act σ hσ
      obtain ⟨m,xe,ke⟩ := equiv u v w hu hv hw h (small hh)
      have mo : u h ∈ O := by simpa [O] using m
      obtain ⟨y',_,ey'⟩ := (u h).property
      obtain ⟨z,_,ez⟩ := (k h).property
      obtain ⟨z',_,ez'⟩ := (k (u h)).property
      refine ⟨u h,mo,y',z,z',ey',ez,ez',cv _ _ ?_,cv _ _ ?_,cw _ _ (k h) ez ?_⟩
      · rw [ey',ey,hu]
      · rw [ha _ mo,ha _ hh]
        unfold b
        rw [hu,xe,map_add]
      · rw [ez',ke]
end

section
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {P : ChartPartition M}
  {V : Submodule ℝ (Loc M r k)} {size : Loc M r k → ℝ}

/-- Recognize a continuous residual as the harmonic projection from its
action on smooth sections. Positivity is only needed on smooth harmonics. -/
theorem harmonicResidual (X : Completion g P G V size) (H : Submodule ℝ V)
    [FiniteDimensional ℝ H] (pos : ∀ h ∈ H, pair g G P h.val h.val = 0 → h = 0)
    (A : X.space.E →L[ℝ] X.space.E)
    (range : ∀ b, A (X.inc b) ∈ H.map X.inc)
    (orth : ∀ b, ∀ h ∈ H, X.test h (A (X.inc b)) = X.test h (X.inc b)) :
    ∃ π : X.space.E →L[ℝ] H.map X.inc, (∀ b, (π b).val = A b) ∧
      (∀ b, π b = 0 ↔ ∀ h ∈ H, X.test h b = 0) ∧
      ∀ h : H.map X.inc, π h.val = h := by
  let I := H.map X.inc
  have closed : IsClosed (I : Set X.space.E) := I.closed_of_finiteDimensional
  have mem (b : X.space.E) : A b ∈ I := by
    refine X.dense.induction ?_ (closed.preimage A.continuous) b
    rintro _ ⟨u,rfl⟩
    exact range u
  have test (b : X.space.E) (h : V) (hh : h ∈ H) : X.test h (A b) = X.test h b := by
    refine X.dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) b
    rintro _ ⟨u,rfl⟩
    exact orth u h hh
  have sep (b : X.space.E) (hb : b ∈ I) (zero : ∀ h ∈ H, X.test h b = 0) : b = 0 := by
    obtain ⟨u,hu,rfl⟩ := hb
    have e := zero u hu
    rw [X.eval] at e
    rw [pos u hu e,map_zero]
  refine ⟨A.codRestrict I mem,fun _ => rfl,?_,?_⟩
  · intro b
    constructor
    · intro e h hh
      have z : A b = 0 := congrArg Subtype.val e
      rw [← test b h hh,z,map_zero]
    · intro e
      exact Subtype.ext (sep _ (mem b) fun h hh => (test b h hh).trans (e h hh))
  · intro h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply sep _ (I.sub_mem (mem h.val) h.property)
    intro u hu
    rw [map_sub,test _ _ hu,sub_self]
end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {P : ChartPartition M} {A : Loc M r 1} {p : ℝ}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

/-- It suffices to estimate the two smooth right inverses and the
differentials. All the projection and inverse identities then persist. -/
theorem extendInverse (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) (R₀ : U →ₗ[ℝ] U)
    (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))
    (F : Completion g P G U (lp g P p G))
    (s : X.space.E →L[ℝ] F.space.E) (t : X.space.E →L[ℝ] Y.space.E)
    (ext : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (gr : Green T Q R) (inv : ∀ b, T (Q (R (T b))) = T b)
    (inv₀ : ∀ b, S (D (R₀ (S b))) = S b)
    (td : ∀ u, T (D u) = 0) (sq : ∀ z, S (Q z) = 0)
    (bound : ∃ C : ℝ, ∀ z, wOne g A P p G (Q (R z)).val ≤ C * lp g P p G z.val)
    (bound₀ : ∃ C : ℝ, ∀ u, wOne g A P p G (D (R₀ u)).val ≤ C * lp g P p G u.val) :
    let H := LinearMap.ker T ⊓ LinearMap.ker S
    let K := LinearMap.ker Q
    let J := H.map X.inc
    let I := K.map Y.inc
    FiniteDimensional ℝ H → FiniteDimensional ℝ K →
    (∀ h ∈ H, pair g G P h.val h.val = 0 → h = 0) →
    (∀ k ∈ K, pair g G P k.val k.val = 0 → k = 0) →
    (∀ h ∈ H, ∀ z, X.test h (X.inc (Q z)) = 0) →
    (∀ h ∈ H, ∀ u, X.test h (X.inc (D u)) = 0) →
    (∀ k ∈ K, ∀ b, Y.test k (Y.inc (T b)) = 0) →
    ∃ (L : Y.space.E →L[ℝ] X.space.E) (proj : X.space.E →L[ℝ] J) (π : Y.space.E →L[ℝ] I),
      (∀ z, L (Y.inc z) = X.inc (Q (R z))) ∧
      (∀ b, proj b = 0 ↔ ∀ v ∈ H, X.test v b = 0) ∧
      (∀ z, π z = 0 ↔ ∀ w ∈ K, Y.test w z = 0) ∧
      (∀ h : J, proj h.val = h) ∧
      (∀ z, proj (L z) = 0 ∧ s (L z) = 0 ∧ t (L z) + (π z).val = z) ∧
      ∀ b, s b = 0 → L (t b) = b - (proj b).val := by
  intro H K J I finH finK posH posK orthQ orthD orthT
  let L := (X.inc.comp (Q.comp R)).extendOfNorm Y.inc
  let L₀ := (X.inc.comp (D.comp R₀)).extendOfNorm F.inc
  have e (z : W) : L (Y.inc z) = X.inc (Q (R z)) := by
    refine LinearMap.extendOfNorm_eq (f := X.inc.comp (Q.comp R)) Y.dense ?_ z
    obtain ⟨C,hC⟩ := bound
    exact ⟨C,fun w => by simpa only [LinearMap.comp_apply,X.norm,Y.norm] using hC w⟩
  have e₀ (u : U) : L₀ (F.inc u) = X.inc (D (R₀ u)) := by
    refine LinearMap.extendOfNorm_eq (f := X.inc.comp (D.comp R₀)) F.dense ?_ u
    obtain ⟨C,hC⟩ := bound₀
    exact ⟨C,fun w => by simpa only [LinearMap.comp_apply,X.norm,F.norm] using hC w⟩
  let B := ContinuousLinearMap.id ℝ X.space.E - L.comp t - L₀.comp s
  let C := ContinuousLinearMap.id ℝ Y.space.E - t.comp L
  have eb (b : V) : B (X.inc b) = X.inc (b - Q (R (T b)) - D (R₀ (S b))) := by
    simp only [B,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,(ext b).1,(ext b).2,e,e₀,map_sub]
  have ec (z : W) : C (Y.inc z) = Y.inc (z - T (Q (R z))) := by
    simp only [C,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,e,(ext _).2,map_sub]
  obtain ⟨proj,hproj,hp,hj⟩ := harmonicResidual X H posH B (by
    intro b
    rw [eb]
    refine ⟨_,⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    · rw [map_sub,map_sub,inv,td,sub_self,sub_zero]
    · rw [map_sub,map_sub,sq,inv₀,sub_zero,sub_self]) (by
    intro b h hh
    rw [eb,map_sub,map_sub,map_sub,map_sub,orthD h hh,orthQ h hh,sub_zero,sub_zero])
  obtain ⟨π,hπ,hk,_⟩ := harmonicResidual Y K posK C (by
    intro z
    rw [ec]
    exact ⟨_,gr.2.2 z,rfl⟩) (by
    intro z k hk
    rw [ec,map_sub,map_sub,orthT k hk,sub_zero])
  refine ⟨L,proj,π,e,hp,hk,hj,?_,?_⟩
  · intro z
    refine ⟨(hp _).mpr ?_,?_,?_⟩
    · intro h hh
      refine Y.dense.induction ?_ (isClosed_eq (by fun_prop) continuous_const) z
      rintro _ ⟨w,rfl⟩
      rw [e,orthQ h hh]
    · refine Y.dense.induction ?_ (isClosed_eq (by fun_prop) continuous_const) z
      rintro _ ⟨w,rfl⟩
      rw [e,(ext _).1,sq,map_zero]
    · rw [hπ]
      exact add_sub_cancel _ _
  · intro b sb
    rw [hproj]
    change L (t b) = b - (b - L (t b) - L₀ (s b))
    rw [sb,map_zero,sub_zero,sub_sub_cancel]
end

/-- Remove the lower-order term in an elliptic estimate for a smooth
parametrix. The compact set is supplied by Rellich. Testing the transpose
excludes a nonzero limit of a normalized counterexample sequence. -/
theorem removeLowerOrder {V X Y E : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V →ₗ[ℝ] X) (e : V →ₗ[ℝ] Y) (a : V →ₗ[ℝ] E)
    (C : ℝ) (est : ∀ b, ‖f b‖ ≤ C * (‖e b‖ + ‖a b‖))
    (rellich : ∃ K : Set E, IsCompact K ∧ ∀ b, ‖f b‖ ≤ 1 → a b ∈ K)
    {ι : Type} (test : ι → E →L[ℝ] ℝ)
    (sep : ∀ x, (∀ i, test i x = 0) → x = 0)
    (weak : ∀ i, ∃ l : Y →L[ℝ] ℝ, ∀ b, test i (a b) = l (e b)) :
    ∃ D : ℝ, 0 < D ∧ ∀ b, ‖f b‖ ≤ D * ‖e b‖ := by
  by_contra! bad
  have ex (n : ℕ) : ∃ b, ‖f b‖ = 1 ∧ ‖e b‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨b,hb⟩ := bad (n + 1) (by positivity)
    have pos : 0 < ‖f b‖ := lt_of_le_of_lt (by positivity) hb
    refine ⟨‖f b‖⁻¹ • b,?_,?_⟩
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pos,
        ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact hb.le
  choose b hb he using ex
  obtain ⟨K,hK,mem⟩ := rellich
  obtain ⟨x,_,φ,hφ,hx⟩ := hK.tendsto_subseq (x := fun n => a (b n))
    (fun n => mem _ (hb n).le)
  have zero : Tendsto (fun n => e (b (φ n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => he (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h : x = 0 := by
    apply sep
    intro i
    obtain ⟨l,hl⟩ := weak i
    have t : Tendsto (fun n => test i (a (b (φ n)))) atTop (𝓝 (test i x)) :=
      (test i).continuous.continuousAt.tendsto.comp hx
    simp only [hl] at t
    have t' : Tendsto (fun n => l (e (b (φ n)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,map_zero] using (l.continuous.tendsto 0).comp zero
    exact tendsto_nhds_unique t t'
  subst x
  have lim : Tendsto (fun n => C * (‖e (b (φ n))‖ + ‖a (b (φ n))‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,add_zero,mul_zero] using
      (zero.norm.add hx.norm).const_mul C
  exact not_le_of_gt zero_lt_one (ge_of_tendsto lim (Eventually.of_forall fun n =>
    (hb (φ n)) ▸ est (b (φ n))))

/-- The terminal Green operator on smooth self-dual two-forms, normalized
to take values perpendicular to the harmonic subspace. -/
theorem existsSmoothGreen : smoothGreen := by
  intro M hc r G B g o dim A asd
  have split := combined_splitting hc asd
  have last := descent_last hc asd split
  let T := dPlus g o dim asd.1
  let Q := plusAdjoint g o dim asd.1
  obtain ⟨R,hR,inv⟩ := greenOfDescent (grad asd.1) T (codiff g asd.1) Q
    (dPlus_grad asd) split.2.2.1 last
    (exact_plus_coclosed g hc o dim asd.1) (coexact_closed hc g o dim asd.1)
  exact ⟨forms B 0,forms B 1,plusForms B g o dim,grad asd.1,T,codiff g asd.1,Q,R,
    Bootstrap.canonicalOperators hc asd,hR,inv⟩

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {P : ChartPartition M} {A : Loc M r 1} {p : ℝ}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

/-- Correct the two residuals separately. For a consistent smooth triple
the correction is zero, and for pure forcing the result is the corresponding
right inverse. -/
def reconstruction (S : V →ₗ[ℝ] U) (T : V →ₗ[ℝ] W)
    (d : U →ₗ[ℝ] V) (q : W →ₗ[ℝ] V) : V × U × W →ₗ[ℝ] V where
  toFun b := b.1 + d (b.2.1 - S b.1) + q (b.2.2 - T b.1)
  map_add' := by
    intro b c
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm]
    abel
  map_smul' := by
    intro c b
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,map_sub,smul_sub,smul_add,RingHom.id_apply]

/-- Rellich and a smooth estimate with a lower order term suffice both
for distributional regularity and for the bounds needed in extendInverse. -/
theorem regularAndBounds (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (d : U →ₗ[ℝ] V) (q : W →ₗ[ℝ] V)
    (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G))
    (sep : ∀ b, (∀ v, E.test v b = 0) → b = 0)
    (rellich : ∃ K : Set E.space.E, IsCompact K ∧ ∀ b, ‖X.inc b‖ ≤ 1 → E.inc b ∈ K)
    (adj : ∀ b u, F.test u (F.inc (S b)) = E.test (D u) (E.inc b))
    (adj' : ∀ b z, Y.test z (Y.inc (T b)) = E.test (Q z) (E.inc b))
    (dual : ∀ v, ∃ u, ∀ f, X.test v (X.inc (d f)) = F.test u (F.inc f))
    (dual' : ∀ v, ∃ z, ∀ f, X.test v (X.inc (q f)) = Y.test z (Y.inc f))
    (C : ℝ) (est : ∀ b : V × U × W,
      let w := reconstruction S T d q b
      ‖X.inc w‖ ≤ C * (‖(E.inc b.1,F.inc b.2.1,Y.inc b.2.2)‖ + ‖E.inc w‖)) :
    Regular g A P p (G := G) D Q ∧
    ∃ C : ℝ, (∀ z, wOne g A P p G (q z).val ≤ C * lp g P p G z.val) ∧
      ∀ u, wOne g A P p G (d u).val ≤ C * lp g P p G u.val := by
  let R := reconstruction S T d q
  let e := E.inc.prodMap (F.inc.prodMap Y.inc)
  have tr (v : V) : ∃ (u : U) (z : W), ∀ b : V × U × W,
      X.test v (X.inc (R b)) = E.test v (E.inc b.1) +
        (F.test u (F.inc b.2.1) - E.test (D u) (E.inc b.1)) +
        (Y.test z (Y.inc b.2.2) - E.test (Q z) (E.inc b.1)) := by
    obtain ⟨u,hu⟩ := dual v
    obtain ⟨z,hz⟩ := dual' v
    refine ⟨u,z,fun b => ?_⟩
    change X.test v (X.inc (b.1 + d (b.2.1 - S b.1) + q (b.2.2 - T b.1))) = _
    rw [map_add,map_add,map_add,map_add,hu,hz,map_sub,map_sub,map_sub,map_sub,
      adj,adj',X.eval,E.eval b.1 v]
  obtain ⟨K,hK,hmem⟩ := rellich
  have weak (v : V) : ∃ l : E.space.E × F.space.E × Y.space.E →L[ℝ] ℝ,
      ∀ b, E.test v ((E.inc.comp R) b) = l (e b) := by
    obtain ⟨u,z,h⟩ := tr v
    let x := ContinuousLinearMap.fst ℝ E.space.E (F.space.E × Y.space.E)
    let y := ContinuousLinearMap.snd ℝ E.space.E (F.space.E × Y.space.E)
    let y₁ := (ContinuousLinearMap.fst ℝ F.space.E Y.space.E).comp y
    let y₂ := (ContinuousLinearMap.snd ℝ F.space.E Y.space.E).comp y
    refine ⟨(E.test v).comp x + ((F.test u).comp y₁ - (E.test (D u)).comp x) +
      ((Y.test z).comp y₂ - (E.test (Q z)).comp x),fun b => ?_⟩
    rw [LinearMap.comp_apply,E.eval,← X.eval]
    exact h b
  obtain ⟨B,hB,h⟩ := removeLowerOrder (X.inc.comp R) e (E.inc.comp R) C est
    ⟨K,hK,fun b => hmem (R b)⟩ E.test sep weak
  refine ⟨regularOfParametrix D Q E F Y X R B hB h tr,B,?_,?_⟩
  · intro z
    have h' : ‖X.inc (R (0,0,z))‖ ≤ B * ‖(E.inc 0,F.inc 0,Y.inc z)‖ := h (0,0,z)
    rw [← X.norm,← Y.norm]
    simpa [R,reconstruction,Prod.norm_def] using h'
  · intro u
    have h' : ‖X.inc (R (0,u,0))‖ ≤ B * ‖(E.inc 0,F.inc u,Y.inc 0)‖ := h (0,u,0)
    rw [← X.norm,← F.norm]
    simpa [R,reconstruction,Prod.norm_def] using h'
end

/-- Transpose the inverse on smooth test sections. Both pairings are
written with the test vector first. -/
theorem inverseTranspose {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W)
    (vpair : V → V → ℝ) (wpair : W → W → ℝ)
    (adj : ∀ b z, vpair b (Q z) = wpair (T b) z)
    (adj' : ∀ b z, vpair (Q z) b = wpair z (T b))
    (range : ∀ z, R z ∈ LinearMap.range T)
    (res : ∀ z, Q (z - T (Q (R z))) = 0)
    (inv : ∀ b, T (Q (R (T b))) = T b) (v : V) (f : W) :
    vpair v (Q (R f)) = wpair (R (T v)) f := by
  have e := res f
  rw [map_sub,sub_eq_zero] at e
  obtain ⟨b,hb⟩ := range (T v)
  calc
    _ = wpair (T v) (R f) := adj _ _
    _ = wpair (T (Q (R (T v)))) (R f) := by rw [inv]
    _ = vpair (Q (R (T v))) (Q (R f)) := (adj _ _).symm
    _ = wpair (R (T v)) (T (Q (R f))) := adj' _ _
    _ = wpair (R (T v)) f := by rw [← hb,← adj,← e,adj]

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000

section
variable {Z V : Type} [TopologicalSpace Z] [AddCommGroup V] [Module ℝ V]

/-- A continuous family of positive semidefinite pairings.
-/
structure FibreMetric (Z V : Type) [TopologicalSpace Z] [AddCommGroup V] [Module ℝ V] where
  fibre : Z → PreInnerProductSpace.Core ℝ V
  cont : ∀ a b : V, Continuous fun x => (fibre x).inner a b

namespace FibreMetric
variable (m : FibreMetric Z V)

def length (a : V) (x : Z) := Real.sqrt ((m.fibre x).inner a a)

lemma nonneg (a : V) (x : Z) : 0 ≤ (m.fibre x).inner a a := (m.fibre x).re_inner_nonneg a

lemma length_cont (a : V) : Continuous (m.length a) := (m.cont a a).sqrt

lemma length_add (a b : V) (x : Z) : m.length (a+b) x ≤ m.length a x + m.length b x := by
  let := m.fibre x
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := V)
  exact norm_add_le a b

lemma length_sub (a b : V) (x : Z) : ‖m.length a x - m.length b x‖ ≤ m.length (a-b) x := by
  let := m.fibre x
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := V)
  exact abs_norm_sub_norm_le a b

lemma length_smul (c : ℝ) (a : V) : m.length (c • a) = ‖c‖ • m.length a := by
  funext x
  let := m.fibre x
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := V)
  let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := V)
  exact norm_smul c a

lemma length_zero : m.length 0 = 0 := by
  simpa using m.length_smul 0 (0 : V)

variable [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
  (μ : Measure Z) [IsFiniteMeasure μ] (q : ℝ≥0∞)

lemma mem (a : V) : MemLp (m.length a) q μ :=
  (m.length_cont a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def size (a : V) := lpNorm (m.length a) q μ

omit [OpensMeasurableSpace Z] [CompactSpace Z] [IsFiniteMeasure μ] in
lemma size_smul (c : ℝ) (a : V) : m.size μ q (c • a) = ‖c‖ * m.size μ q a := by
  unfold size
  rw [length_smul,lpNorm_const_smul]
  simp

lemma size_add (hq : 1 ≤ q) (a b : V) :
    m.size μ q (a+b) ≤ m.size μ q a + m.size μ q b := by
  refine le_trans (lpNorm_mono_real ((m.mem μ q a).add (m.mem μ q b)) ?_)
    (lpNorm_add_le (m.mem μ q a) hq)
  intro x
  rw [Real.norm_of_nonneg (show 0 ≤ m.length (a+b) x from Real.sqrt_nonneg _)]
  exact m.length_add a b x

lemma size_zero [μ.IsOpenPosMeasure] (hq : q ≠ 0)
    (separates : ∀ a : V, (∀ x, (m.fibre x).inner a a = 0) → a = 0) (a : V) (h : m.size μ q a = 0) : a = 0 := by
  have e := Measure.eq_of_ae_eq ((lpNorm_eq_zero (m.mem μ q a) hq).mp h)
    (m.length_cont a) continuous_zero
  apply separates a
  intro x
  exact (Real.sqrt_eq_zero (m.nonneg a x)).mp (congrFun e x)

omit [CompactSpace Z] [IsFiniteMeasure μ] in
lemma size_eq (p : ℝ) (hp : 0 < p) (a : V) :
    m.size μ (ENNReal.ofReal p) a =
    (∫ x, ((m.fibre x).inner a a) ^ (p/2) ∂μ) ^ p⁻¹ := by
  rw [size,lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (m.length_cont a).aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [length,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul (m.nonneg a x)]
  ring_nf

@[instance_reducible] def integralCore : PreInnerProductSpace.Core ℝ V where
  inner a b := ∫ x, (m.fibre x).inner a b ∂μ
  conj_inner_symm a b := by
    change (∫ x, (m.fibre x).inner b a ∂μ) = _
    exact integral_congr_ae (Eventually.of_forall fun x => (m.fibre x).conj_inner_symm a b)
  re_inner_nonneg a := integral_nonneg (m.nonneg a)
  add_left a b c := by
    simp_rw [PreInnerProductSpace.Core.add_left]
    exact integral_add (((m.cont a c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrable (le_refl 1))
      (((m.cont b c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrable (le_refl 1))
  smul_left a b c := by
    change (∫ x, (m.fibre x).inner (c • a) b ∂μ) = _
    simp_rw [PreInnerProductSpace.Core.smul_left]
    exact integral_const_mul _ _

lemma size_two (a : V) : m.size μ 2 a = Real.sqrt ((m.integralCore μ).inner a a) := by
  have h := m.size_eq μ 2 (by norm_num) a
  rw [Real.sqrt_eq_rpow]
  norm_num at h
  exact h

lemma cauchy (a b : V) :
    ‖(m.integralCore μ).inner a b‖ ≤ m.size μ 2 a * m.size μ 2 b := by
  rw [size_two,size_two]
  let := m.integralCore μ
  exact InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℝ) a b

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z] in
lemma size_two_le (hq : 2 ≤ q) (ht : q ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Z → ℝ, MemLp f q μ → lpNorm f 2 μ ≤ C * lpNorm f q μ := by
  let r := 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal
  have hr : 0 ≤ r := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
    (ENNReal.toReal_mono ht hq))
  refine ⟨(μ Set.univ ^ r).toReal, ENNReal.toReal_nonneg,fun f hf => ?_⟩
  rw [mul_comm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top _ _)))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable)

end FibreMetric
end

section
variable {M : Manifold} {k r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}
  {P : ChartPartition M} {V : Submodule ℝ (Loc M r k)}

/-- Complete an intrinsic norm and extend each integration functional
continuously from the dense space of smooth sections. -/
theorem completeSize (size : Loc M r k → ℝ)
    (smul : ∀ (t : ℝ) (a : V), size (t • a).val = ‖t‖ * size a.val)
    (add : ∀ a b : V, size (a+b).val ≤ size a.val + size b.val)
    (sep : ∀ a : V, size a.val = 0 → a = 0)
    (test : V → V →ₗ[ℝ] ℝ) (eval : ∀ a b, test b a = pair g G P a.val b.val)
    (bd : ∀ b, ∃ C, ∀ a, ‖test b a‖ ≤ C * size a.val) :
    Nonempty (Completion g P G V size) := by
  let n : AddGroupNorm V := {
    toFun := fun a => size a.val
    map_zero' := by simpa using smul 0 (0 : V)
    add_le' := add
    neg' := fun a => by simpa using smul (-1) a
    eq_zero_of_map_eq_zero' := sep }
  let := n.toNormedAddCommGroup
  let : NormedSpace ℝ V := ⟨fun c a => (smul c a).le⟩
  let E : Banach := { E := UniformSpace.Completion V }
  let i : V →ₗᵢ[ℝ] E.E := UniformSpace.Completion.toComplₗᵢ
  have hd : DenseRange i.toLinearMap := UniformSpace.Completion.denseRange_coe
  refine ⟨⟨E,i.toLinearMap,hd,i.injective,i.norm_map,
    fun b => (test b).extendOfNorm i.toLinearMap,?_⟩⟩
  intro a b
  rw [LinearMap.extendOfNorm_eq hd _ a,eval]
  obtain ⟨C,hC⟩ := bd b
  exact ⟨C,fun x => by rw [LinearIsometry.coe_toLinearMap,i.norm_map]; exact hC x⟩
end

section
variable {M : Manifold} {k r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}
  {P : ChartPartition M} {V : Submodule ℝ (Loc M r k)}
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] (m : FibreMetric M V) (q : ℝ≥0∞)
  (size : Loc M r k → ℝ)

theorem intrinsicCompletion [μ.IsOpenPosMeasure]
    (separates : ∀ a : V, (∀ x, (m.fibre x).inner a a = 0) → a = 0) (hq : 2 ≤ q) (ht : q ≠ ⊤)
    (eq : ∀ u : V, size u.val = m.size μ q u)
    (pairing : ∀ a b : V, pair g G P a.val b.val = (m.integralCore μ).inner a b) :
    Nonempty (Completion g P G V size) := by
  have one : 1 ≤ q := le_trans (by norm_num) hq
  let test (b : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun a => (m.integralCore μ).inner a b
      map_add' := fun a c => (m.integralCore μ).add_left a c b
      map_smul' := fun t a => (m.integralCore μ).smul_left a b t }
  apply completeSize size _ _ _ test (fun a b => (pairing a b).symm)
  · intro b
    obtain ⟨C,_,h⟩ := FibreMetric.size_two_le μ q hq ht
    refine ⟨C * m.size μ 2 b,fun a => ?_⟩
    rw [eq,mul_right_comm]
    exact (m.cauchy μ a b).trans (mul_le_mul_of_nonneg_right (h _ (m.mem μ q a)) lpNorm_nonneg)
  · intro t a
    rw [eq,eq,m.size_smul]
  · intro a b
    rw [eq,eq,eq]
    exact m.size_add μ q one a b
  · intro a ha
    rw [eq] at ha
    exact m.size_zero μ q (zero_lt_one.trans_le one).ne' separates _ ha

private lemma length_dist [Fact (1 ≤ q)] (u v : V) :
    dist ((m.mem μ q u).toLp _) ((m.mem μ q v).toLp _) ≤ m.size μ q (u - v) := by
  rw [dist_eq_norm,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub _ _),
    eLpNorm_congr_ae ((m.mem μ q u).coeFn_toLp.sub (m.mem μ q v).coeFn_toLp)]
  exact lpNorm_mono_real (m.mem μ q (u-v)) (m.length_sub u v)

/-- Test functions separate points of the Lᵖ completion. The scalar
lengths converge in Lᵖ by the reverse triangle inequality. A vector
annihilated by all tests has lengths tending to zero in L². -/
theorem completionSeparated (hq : 2 ≤ q) (ht : q ≠ ⊤)
    (eq : ∀ u : V, size u.val = m.size μ q u)
    (pairing : ∀ a b : V, pair g G P a.val b.val = (m.integralCore μ).inner a b)
    (E : Completion g P G V size) (b : E.space.E) (hb : ∀ v, E.test v b = 0) : b = 0 := by
  let : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  obtain ⟨C,hC,bound⟩ := FibreMetric.size_two_le μ q hq ht
  have bd (v : V) (y : E.space.E) :
      ‖E.test v y‖ ≤ C * ‖y‖ * m.size μ 2 v := by
    refine E.dense.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    rw [E.eval,pairing,E.norm,eq]
    exact (m.cauchy μ u v).trans (mul_le_mul_of_nonneg_right (bound _ (m.mem μ q u)) lpNorm_nonneg)
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (E.dense b)
  choose u hu using hs
  have l : Tendsto (fun n => E.inc (u n)) atTop (𝓝 b) := by simpa only [hu] using lim
  have l₂ : Tendsto (fun n => m.size μ 2 (u n)) atTop (𝓝 0) := by
    have t : Tendsto (fun n => C * ‖E.inc (u n) - b‖) atTop (𝓝 0) := by
      simpa using (l.sub_const b).norm.const_mul C
    refine squeeze_zero (fun n => lpNorm_nonneg) (fun n => ?_) t
    have h := bd (u n) (E.inc (u n) - b)
    rw [map_sub,hb,sub_zero,E.eval,pairing] at h
    by_cases hn : m.size μ 2 (u n) = 0
    · rw [hn]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne lpNorm_nonneg (Ne.symm hn))
    refine le_trans ?_ h
    change m.size μ 2 (u n) * m.size μ 2 (u n) ≤ _
    rw [← sq,m.size_two,Real.sq_sqrt (show 0 ≤ (m.integralCore μ).inner (u n) (u n) from
      (m.integralCore μ).re_inner_nonneg _)]
    exact le_abs_self _
  let f := fun n => (m.mem μ q (u n)).toLp _
  have cf : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp l.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => (length_dist μ m q (u i) (u j)).trans_lt ?_⟩
    simpa only [dist_eq_norm,← map_sub,E.norm,eq] using hN i hi j hj
  obtain ⟨a,la⟩ := cauchySeq_tendsto_of_complete cf
  have za : lpNorm a 2 μ ≤ 0 := by
    have t : Tendsto (fun n => m.size μ 2 (u n) + C * ‖f n - a‖) atTop (𝓝 0) := by
      simpa using l₂.add ((la.sub_const a).norm.const_mul C)
    apply ge_of_tendsto t
    filter_upwards with n
    refine (lpNorm_le_lpNorm_add_lpNorm_sub ((m.mem μ q (u n)).mono_exponent hq)
      (by norm_num)).trans (add_le_add le_rfl ?_)
    rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub _ _),
      eLpNorm_congr_ae ((m.mem μ q (u n)).coeFn_toLp.sub (EventuallyEq.rfl : a =ᵐ[μ] a))]
    exact bound _ ((m.mem μ q (u n)).sub (Lp.memLp a))
  have az : a = 0 := by
    apply Lp.ext
    exact ((lpNorm_eq_zero ((Lp.memLp a).mono_exponent hq) (by norm_num)).mp
      (le_antisymm za lpNorm_nonneg)).trans ((Lp.coeFn_zero ℝ q μ).symm)
  have hn : Tendsto (fun n => ‖f n‖) atTop (𝓝 ‖b‖) := by
    simpa only [f,Lp.norm_toLp,toReal_eLpNorm,E.norm,eq,FibreMetric.size] using l.norm
  exact norm_eq_zero.mp ((tendsto_nhds_unique hn la.norm).trans (by rw [az,norm_zero]))
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
variable {M : Manifold} {k r : ℕ} {G : StructureGroup r} (g : RiemannianMetric M)
  {V : Submodule ℝ (Loc M r k)}

lemma diagPair_symm (G : StructureGroup r) (x : M) (a b : V)
    (ha : ∀ v, a.val x x v ∈ G.lie) (hb : ∀ v, b.val x x v ∈ G.lie) :
    diagPair g G x a b = diagPair g G x b a := by
  have h : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  unfold diagPair formPair
  dsimp only
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.symm _ (ha _) _ (hb _)]
  congr 1
  exact Finset.prod_congr rfl fun l _ =>
    congrArg (fun z : Matrix (Fin M.dim) (Fin M.dim) ℝ => z (i l) (j l)) h

structure SectionMetric (G : StructureGroup r) (V : Submodule ℝ (Loc M r k)) : Prop where
  lie : ∀ (a : V) (x : M) v, a.val x x v ∈ G.lie
  cont : ∀ a b : V, Continuous fun x => diagPair g G x a b
  nonneg : ∀ (a : V) (x : M), 0 ≤ diagPair g G x a a
  sep : ∀ a : V, (∀ x, diagPair g G x a a = 0) → a = 0

def SectionMetric.toMetric (s : SectionMetric g G V) : FibreMetric M V where
  fibre x := {
    inner := diagPair g G x
    conj_inner_symm := fun a b => diagPair_symm g G x b a (s.lie b x) (s.lie a x)
    re_inner_nonneg := fun a => s.nonneg a x
    add_left := by
      intro a b c
      simp [diagPair,formPair,map_add,mul_add,Finset.sum_add_distrib]
    smul_left := by
      intro a b t
      simp [diagPair,formPair,map_smul,Finset.mul_sum,mul_left_comm] }
  cont := s.cont

structure IntegralMeasure [MeasurableSpace M] (μ : Measure M) : Prop where
  eq : ∀ P : ChartPartition M, ∀ f : M → ℝ, Continuous f → Gauge.integral g P f = ∫ x, f x ∂μ

variable [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : IntegralMeasure g μ) (s : SectionMetric g G V) (P : ChartPartition M)
include s hμ
omit [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
lemma bundleSize (p : ℝ) (hp : 0 < p) (u : V) :
    lp g P p G u.val = (s.toMetric g).size μ (ENNReal.ofReal p) u := by
  rw [FibreMetric.size_eq _ _ p hp]
  exact congrArg (fun t : ℝ => t ^ p⁻¹)
    (hμ.eq P _ ((s.cont u u).rpow_const fun x => Or.inr (by positivity)))

omit [μ.IsOpenPosMeasure] in
lemma bundlePair (a b : V) : pair g G P a.val b.val = ((s.toMetric g).integralCore μ).inner a b :=
  hμ.eq P _ (s.cont a b)

lemma pair_sep (u : V) (h : pair g G P u.val u.val = 0) : u = 0 := by
  rw [bundlePair g μ hμ s] at h
  apply (s.toMetric g).size_zero μ 2 (by norm_num) s.sep
  rw [FibreMetric.size_two,h,Real.sqrt_zero]

lemma lpSpace (p : ℝ) (hp : 2 < p) :
    ∃ E : Completion g P G V (lp g P p G), ∀ b, (∀ v, E.test v b = 0) → b = 0 := by
  have h : 2 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have eq := bundleSize g μ hμ s P p (by linarith)
  have pairing := bundlePair g μ hμ s P
  obtain ⟨E⟩ := intrinsicCompletion μ (s.toMetric g) _ _ s.sep h ENNReal.ofReal_ne_top eq pairing
  exact ⟨E,completionSeparated μ (s.toMetric g) _ _ h ENNReal.ofReal_ne_top eq pairing E⟩
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding
  chartWeight_continuous from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

variable {M : Manifold}
local instance manifoldMeas (M : Manifold) : MeasurableSpace M := borel M
local instance manifoldBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Use a single finite measure with full support for every partition. -/
theorem riemannianMeasure (hc : Closed M) (g : RiemannianMetric M) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ IntegralMeasure g μ := by
  let := hc.1
  let d := Transport.metric g
  obtain ⟨μ,hr,hfin,he,_⟩ := measure_chart_exists d
  let : μ.Regular := hr
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  refine ⟨μ,inferInstance,⟨?_⟩,⟨?_⟩⟩
  · rintro U hU ⟨x,hx⟩ zero
    let e := extChartAt M.model x
    let c := Atlas.chart M x
    let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
    have hc' := M.compatible (chart_mem_atlas _ x)
    let V := (Subtype.val : c.source → M) ⁻¹' U
    have null : μ.comap (Subtype.val : c.source → M) V = 0 := by
      rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply]
      exact measure_mono_null (Set.image_preimage_subset _ _) zero
    rw [measure_chart_local d μ he K c hc',
      withDensity_apply_eq_zero (chartWeight_continuous d K c hc').measurable.ennreal_ofReal,
      (chartEmbedding_measurableEmbedding c).comap_apply] at null
    have interior : M.model.IsInteriorPoint x := by
      apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      change x ∉ M.model.boundary M
      rw [hc.2]
      simp
    have ht : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
      (M.model.isInteriorPoint_iff.mp interior)
    have near : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
      apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
      exact hU.mem_nhds (by rw [e.left_inv (mem_extChartAt_source x)]; exact hx)
    apply (Measure.measure_pos_of_mem_nhds volume (x := e x) ?_).ne' null
    filter_upwards [ht,near] with y hy hyU
    have hm : e.symm y ∈ c.source := by
      have h := e.map_target hy
      rw [show e = extChartAt M.model x from rfl,extChartAt_source] at h
      exact h
    let z : c.source := ⟨e.symm y,hm⟩
    refine ⟨z,⟨?_,hyU⟩,(Support.AtlasComparison.extValue M x (e.symm y)).symm.trans
      (e.right_inv hy)⟩
    have density := density_coordinates d K c hc' z
    apply (ENNReal.ofReal_pos.mpr _).ne'
    rw [chartWeight,density.1]
    exact density.2
  · intro P f hf
    let w : C_c(M,ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
    exact ((he w).trans (Support.Integration.volumeComparison M g d
      (Transport.pairing_eq g) P w)).symm
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
variable {M : Manifold} {k r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}
  {P : ChartPartition M} {V : Submodule ℝ (Loc M r k)}
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The derivative term may have a kernel. The zeroth order term gives
a genuine norm on the sum and controls all smooth L² tests. -/
theorem sobolevCompletion (hμ : IntegralMeasure g μ) (s : SectionMetric g G V)
    (P : ChartPartition M) (p : ℝ) (hp : 2 < p)
    (w : Loc M r k → ℝ) (d : FibreMetric M V)
    (hw : ∀ b : V, w b.val = lp g P p G b.val + d.size μ (ENNReal.ofReal p) b) :
    Nonempty (Completion g P G V w) := by
  let q := ENNReal.ofReal p
  have hq : 2 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  have h1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨E,_⟩ := lpSpace g μ hμ s P p hp
  let test := fun b => (E.test b).toLinearMap.comp E.inc
  have norm (b : V) : w b.val = ‖E.inc b‖ + d.size μ q b := by rw [E.norm,hw]
  have ctrl (b : V) : ‖E.inc b‖ ≤ w b.val := by
    rw [norm b]
    exact le_add_of_nonneg_right lpNorm_nonneg
  apply completeSize w _ _ _ test E.eval
  · intro b
    exact ⟨‖E.test b‖,fun a => ((E.test b).le_opNorm (E.inc a)).trans
      (mul_le_mul_of_nonneg_left (ctrl a) (norm_nonneg _))⟩
  · intro c b
    rw [norm,norm,map_smul,norm_smul,d.size_smul,mul_add]
  · intro b v
    rw [norm,norm,norm,map_add,add_add_add_comm ‖E.inc b‖]
    exact add_le_add (norm_add_le _ _) (d.size_add μ q h1 b v)
  · intro b hb
    apply E.inj
    rw [map_zero]
    exact norm_le_zero_iff.mp ((ctrl b).trans_eq hb)
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
  {A : Loc M r 1} {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

set_option backward.isDefEq.respectTransparency false in
lemma zeroPair {k : ℕ} (P : ChartPartition M) (b : Loc M r k) :
    pair g G P 0 b = 0 ∧ pair g G P b 0 = 0 := by
  simp [pair,Gauge.integral,formPair]

/-- The degree-zero Green inverse, with the same range normalization as
the terminal Green inverse, and the adjoint complex identity. -/
theorem initialGreen (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V)
    (ops : Operators B g o dim A D T S Q)
    (mid : LinearMap.ker (S.prod T) ⊔ LinearMap.range (D.coprod Q) = ⊤)
    (target : LinearMap.ker (D.coprod Q) ⊔ LinearMap.range (S.prod T) = ⊤)
    (P : ChartPartition M)
    (pu : ∀ a : U, pair g G P a.val a.val = 0 → a = 0)
    (pv : ∀ a : V, pair g G P a.val a.val = 0 → a = 0) :
    (∀ z, S (Q z) = 0) ∧
    ∃ R : U →ₗ[ℝ] U, ((∀ u, R u ∈ LinearMap.range S) ∧ (∀ u, D u = 0 → R u = 0) ∧
      ∀ u, D (u - S (D (R u))) = 0) ∧ ∀ b, S (D (R (S b))) = S b := by
  obtain ⟨_,_,_,_,_,adj,td,_⟩ := ops
  obtain ⟨ad,aq⟩ := adj P
  have sq (z : W) : S (Q z) = 0 := by
    apply pu
    rw [← ad,← aq,td]
    exact (zeroPair P _).1
  have ds (b : V) (h : D (S b) = 0) : S b = 0 := by
    apply pu
    rw [← ad,h]
    exact (zeroPair P _).1
  have sd (a : U) (h : S (D a) = 0) : D a = 0 := by
    apply pv
    rw [ad,h]
    exact (zeroPair P _).2
  refine ⟨sq,normalizedInverse S D ?_ ?_ ds sd⟩
  · intro a
    have mem : (a,0) ∈ LinearMap.ker (D.coprod Q) ⊔ LinearMap.range (S.prod T) := by
      rw [target]; exact Submodule.mem_top
    obtain ⟨⟨u,z⟩,hz,_,⟨b,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
    have hu : u + S b = a := congrArg Prod.fst e
    change D u + Q z = 0 at hz
    have h := congrArg S hz
    rw [map_add,sq,add_zero,map_zero] at h
    exact ⟨b,by rw [← hu,add_sub_cancel_right,sd u h]⟩
  · intro b
    have mem : b ∈ LinearMap.ker (S.prod T) ⊔ LinearMap.range (D.coprod Q) := by
      rw [mid]; exact Submodule.mem_top
    obtain ⟨c,hc,_,⟨⟨a,z⟩,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
    have hs : S c = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hc)
    change c + (D a + Q z) = b at e
    exact ⟨a,by rw [← e,map_add,map_add,hs,sq,zero_add,add_zero]⟩
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open C601 Support.HodgeSquare
open scoped Matrix.Norms.Elementwise
section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {x a : M} {o : Orientation M} {dim : M.dim = 4}
    (g : RiemannianMetric M)

theorem formMetrics (hc : Closed M) (B : Principal M G) (o : Orientation M) (dim : M.dim = 4) :
    SectionMetric g G (forms B 0) ∧ SectionMetric g G (forms B 1) ∧
    SectionMetric g G (plusForms B g o dim) := by
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  refine ⟨⟨fun u x => (u.property.1.1 x).2 x (B.covers x),m.continuousU,?_,?_⟩,
    ⟨fun u x => (u.property.1.1 x).2 x (B.covers x),m.continuousV,
      fun u x => (one_square g u x).1,fun u h => diagonal_zero u fun x =>
        (one_square g u x).2 (h x)⟩,
    ⟨fun u x => (u.property.1.1.1 x).2 x (B.covers x),m.continuousW,?_,?_⟩⟩
  · intro u x
    rw [diagPair,pair0_eq]
    exact inner_nonneg (G := G) ((u.property.1.1 x).2 x (B.covers x) _)
  · intro u h
    apply diagonal_zero
    intro x
    have he := h x
    rw [diagPair,pair0_eq] at he
    have hn : val0 (u.val x) x = 0 := by
      by_contra ne
      exact (G.positive _ ((u.property.1.1 x).2 x (B.covers x) _) ne).ne' he
    apply AlternatingMap.ext
    intro v
    rw [zero_eval (u.val x),hn,zero_apply]
  · intro u x
    rw [diagPair,pair2_eq]
    exact (two_square g (P := B) ⟨u.val,u.property.1⟩ x).1
  · intro u h
    let v : forms B 2 := ⟨u.val,u.property.1⟩
    suffices v = 0 from Subtype.ext (congrArg (fun t : forms B 2 => t.val) this)
    apply diagonal_zero
    intro x
    apply (two_square g v x).2
    have he := h x
    rw [diagPair,pair2_eq] at he
    exact he

open Calculus.TensorEstimate

def derivativeMetric (hA : PrincipalConnection B A) : FibreMetric M (forms B 1) where
  fibre x := {
    inner := derivativePair g A x
    conj_inner_symm := by
      intro b c
      obtain ⟨e,he⟩ := existsON g x
      change derivativePair g A x c b = derivativePair g A x b c
      rw [derivativePair_on g A c b he,derivativePair_on g A b c he]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        G.symm _ (nabla_mem g hA c _ _) _ (nabla_mem g hA b _ _)
    re_inner_nonneg := by
      intro b
      obtain ⟨e,he⟩ := existsON g x
      change 0 ≤ derivativePair g A x b b
      rw [derivativePair_on g A b b he]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        inner_nonneg (G := G) (nabla_mem g hA b _ _)
    add_left := by
      intro b c u
      have add (v w : Tangent M x) : nablaForm g A (b+c) x v w =
          nablaForm g A b x v w + nablaForm g A c x v w := map_add (nablaEntry g A B v w) b c
      simp only [derivativePair,traceMetric,add,map_add,LinearMap.add_apply,mul_add,
        Finset.sum_add_distrib]
    smul_left := by
      intro b c t
      have scale (v w : Tangent M x) : nablaForm g A (t • b) x v w =
          t • nablaForm g A b x v w := map_smul (nablaEntry g A B v w) t b
      obtain ⟨e,he⟩ := existsON g x
      change derivativePair g A x (t • b) c = t * derivativePair g A x b c
      rw [derivativePair_on g A _ _ he,derivativePair_on g A _ _ he]
      simp only [scale,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum] }
  cont := derivativePair_cont g hA

lemma splitNorm [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : IntegralMeasure g μ)
    (P : ChartPartition M) (hA : PrincipalConnection B A) (p : ℝ) (hp : 0 < p)
    (b : forms B 1) : wOne g A P p G b.val = lp g P p G b.val +
      (derivativeMetric g hA).size μ (ENNReal.ofReal p) b := by
  rw [FibreMetric.size_eq _ _ p hp]
  have e := hμ.eq P (fun x => derivativePair g A x b b ^ (p/2))
    ((derivativePair_cont g hA b b).rpow_const fun x => Or.inr (by positivity))
  change _ = lp g P p G b.val + (∫ x, derivativePair g A x b b ^ (p/2) ∂μ) ^ p⁻¹
  rw [← e]
  simp only [derivativePair_formula]
  rfl

theorem wOneSpace [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (hμ : IntegralMeasure g μ)
    (P : ChartPartition M) (hA : PrincipalConnection B A)
    (s : SectionMetric g G (forms B 1)) (p : ℝ) (hp : 2 < p) :
    Nonempty (Completion g P G (forms B 1) (wOne g A P p G)) := by
  apply sobolevCompletion μ hμ s P p hp _ (derivativeMetric g hA)
  exact splitNorm g μ hμ P hA p (by linarith)
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open C601 Support.HodgeSquare
section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {A : Loc M r 1} {x a : M} {o : Orientation M} {dim : M.dim = 4} {g : RiemannianMetric M}

open Bootstrap.ProductEstimate

def curvatureForm (h : PrincipalConnection B A) (a : M) :=
  C601.F (B.opened a) (h.1 a).1

lemma curvatureSpec (h : PrincipalConnection B A) (a : M) :
    Curvature (B.patch a) (A a) (curvatureForm h a) :=
  ⟨Fs _ _,fun _ hx v => (Fe _ _ hx v).trans (curv _ _ _).symm⟩

lemma asd_project (h : PrincipalConnection B A) :
    AntiSelfDual B g o dim A ↔ ∀ a x, x ∈ B.patch a →
      project g o dim x r (curvatureForm h a x) = 0 := by
  have aux (x : M) (f : FormAt x (Mat r) 2) :
      hodgeStar g o x (show 2+2 = M.dim from dim.symm) f (-f) ↔ project g o dim x r f = 0 := by
    have hs := star_spec g o dim f
    change _ ↔ (2:ℝ)⁻¹ • (f + starTwo g o dim x r f) = 0
    rw [inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0),smul_zero]
    constructor
    · intro h'
      rw [uniqueStar o _ f hs h',add_neg_cancel]
    · intro e
      rwa [eq_neg_of_add_eq_zero_right e] at hs
  constructor
  · rintro ⟨_,e⟩ a x hx
    obtain ⟨F,hF,sd⟩ := e a
    have eq : curvatureForm h a x = F x := AlternatingMap.ext fun v =>
      ((curvatureSpec h a).2 x hx v).trans (hF.2 x hx v).symm
    rw [eq]
    exact (aux x _).mp (sd x hx)
  · exact fun e => ⟨h,fun a => ⟨_,curvatureSpec h a,fun x hx => (aux x _).mpr (e a x hx)⟩⟩

lemma curvature_add (h : PrincipalConnection B A) (b : forms B 1) (hx : x ∈ B.patch a) :
    curvatureForm (addPotential h b) a x = curvatureForm h a x + (curl h b).val a x +
      (mixed h b b).val a x := by
  apply AlternatingMap.ext
  intro v
  rw [add_apply,add_apply,(curvatureSpec (addPotential h b) a).2 x hx,
    (curvatureSpec h a).2 x hx,curv,curv,Rext,Rext,curl_eq h b a x hx,second_formula]
  have e (X : TangentField M) :
      ev (A a + b.val a) X = ev (A a) X + ev (b.val a) X := rfl
  have d (u v : Tangent M x) := dir_add
    (evS (B.opened a) (h.1 a).1 hx (extVF v)).md
    (evS (B.opened a) (b.property.1.1 a).1 hx (extVF v)).md (X := extend x u)
  rw [mixed_diag h b hx,wedge,perms2]
  simp only [e,d,Pi.add_apply,alt1]
  simp [ev]
  noncomm_ring

theorem curvatureCriterion (asd : AntiSelfDual B g o dim A) (b : forms B 1) :
    dPlus g o dim asd.1 b + quadraticPlus g o dim asd.1 b b = 0 ↔
      AntiSelfDual B g o dim (A + b.val) := by
  rw [asd_project (addPotential asd.1 b)]
  have e (a x : M) (hx : x ∈ B.patch a) :
      project g o dim x r (curvatureForm (addPotential asd.1 b) a x) =
        (dPlus g o dim asd.1 b + quadraticPlus g o dim asd.1 b b).val a x := by
    rw [curvature_add asd.1 b hx,map_add,map_add,(asd_project asd.1).mp asd a x hx,zero_add]
    rfl
  constructor
  · intro h a x hx
    rw [e a x hx,h]
    rfl
  · intro h
    apply Subtype.ext
    funext a x
    by_cases hx : x ∈ B.patch a
    · exact (e a x hx).symm.trans (h a x hx)
    · exact (dPlus g o dim asd.1 b + quadraticPlus g o dim asd.1 b b).property.1.2 a x hx
end

end

section
open scoped CompactlySupported ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4} {g : RiemannianMetric M}

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- All four completions in the weak estimate, for the prescribed metric,
connection, partition and exponent. Smooth tests separate the Lᵖ factors. -/
theorem deformationSpaces (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (p : ℝ) (hp : 2 < p) :
    ∃ (E : Completion g P G (forms B 1) (lp g P p G))
      (F : Completion g P G (forms B 0) (lp g P p G))
      (Y : Completion g P G (plusForms B g o dim) (lp g P p G))
      (_X : Completion g P G (forms B 1) (wOne g A P p G)),
      (∀ b, (∀ v, E.test v b = 0) → b = 0) ∧
      (∀ b, (∀ v, F.test v b = 0) → b = 0) ∧
      ∀ b, (∀ v, Y.test v b = 0) → b = 0 := by
  let := hc.1
  obtain ⟨μ,fin,op,hμ⟩ := riemannianMeasure hc g
  obtain ⟨u,v,w⟩ := formMetrics g hc B o dim
  obtain ⟨E,hE⟩ := lpSpace g μ hμ v P p hp
  obtain ⟨F,hF⟩ := lpSpace g μ hμ u P p hp
  obtain ⟨Y,hY⟩ := lpSpace g μ hμ w P p hp
  obtain ⟨X⟩ := wOneSpace g μ hμ P asd.1 v p hp
  exact ⟨E,F,Y,X,hE,hF,hY⟩

theorem smoothInverses (hc : Closed M) (asd : AntiSelfDual B g o dim A) :
    let D := grad asd.1
    let S := codiff g asd.1
    let T := dPlus g o dim asd.1
    let Q := plusAdjoint g o dim asd.1
    Operators B g o dim A D T S Q ∧ (∀ z, S (Q z) = 0) ∧
      ∃ (R : plusForms B g o dim →ₗ[ℝ] plusForms B g o dim)
        (R₀ : forms B 0 →ₗ[ℝ] forms B 0),
        Green T Q R ∧ (∀ b, T (Q (R (T b))) = T b) ∧
        ((∀ u, R₀ u ∈ LinearMap.range S) ∧ (∀ u, D u = 0 → R₀ u = 0) ∧
          ∀ u, D (u - S (D (R₀ u))) = 0) ∧ ∀ b, S (D (R₀ (S b))) = S b := by
  intro D S T Q
  let := hc.1
  have split := combined_splitting hc asd
  have last := descent_last hc asd split
  have ops : Operators B g o dim A D T S Q :=
    Bootstrap.canonicalOperators hc asd
  obtain ⟨R,hR,inv⟩ := greenOfDescent D T S Q
    (dPlus_grad asd) split.2.2.1 last
    (exact_plus_coclosed g hc o dim asd.1) (coexact_closed hc g o dim asd.1)
  obtain ⟨_,_,P,_⟩ := volumeData M hc g
  obtain ⟨μ,fin,op,hμ⟩ := riemannianMeasure hc g
  obtain ⟨u,v,_⟩ := formMetrics g hc B o dim
  obtain ⟨sq,R₀,hR₀,inv₀⟩ := initialGreen D T S Q ops split.2.2.1 split.2.2.2 P
    (pair_sep g μ hμ u P) (pair_sep g μ hμ v P)
  exact ⟨ops,sq,R,R₀,hR,inv,hR₀,inv₀⟩
end

end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {P : ChartPartition M} {A : Loc M r 1} {p : ℝ}
  {B : Principal M G} {o : Orientation M} {dim : M.dim = 4}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

lemma SectionMetric.symmetric {k : ℕ} {L : Submodule ℝ (Loc M r k)}
    (s : SectionMetric g G L) (P : ChartPartition M) (a b : L) :
    pair g G P a.val b.val = pair g G P b.val a.val :=
  congrArg (Gauge.integral g P) (funext fun x =>
    diagPair_symm g G x a b (s.lie a x) (s.lie b x))

/-- The two smooth normalized inverses supply the transpose tests needed
to upgrade an estimate on smooth sections to the distributional statement. -/
theorem regularOfSmoothEstimate
    (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) (R₀ : U →ₗ[ℝ] U)
    (ops : Operators B g o dim A D T S Q)
    (gr : Green T Q R) (inv : ∀ b, T (Q (R (T b))) = T b)
    (gr₀ : (∀ u, R₀ u ∈ LinearMap.range S) ∧ (∀ u, D u = 0 → R₀ u = 0) ∧
      ∀ u, D (u - S (D (R₀ u))) = 0) (inv₀ : ∀ b, S (D (R₀ (S b))) = S b)
    (u : SectionMetric g G U) (v : SectionMetric g G V) (w : SectionMetric g G W)
    (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G))
    (sep : ∀ b, (∀ a, E.test a b = 0) → b = 0)
    (rellich : ∃ K : Set E.space.E, IsCompact K ∧ ∀ b, ‖X.inc b‖ ≤ 1 → E.inc b ∈ K)
    (C : ℝ) (est : ∀ b : V × U × W,
      let a := reconstruction S T (D.comp R₀) (Q.comp R) b
      ‖X.inc a‖ ≤ C * (‖(E.inc b.1,F.inc b.2.1,Y.inc b.2.2)‖ + ‖E.inc a‖)) :
    Regular g A P p (G := G) D Q ∧
    ∃ C : ℝ, (∀ z, wOne g A P p G (Q (R z)).val ≤ C * lp g P p G z.val) ∧
      ∀ a, wOne g A P p G (D (R₀ a)).val ≤ C * lp g P p G a.val := by
  obtain ⟨ad,aq⟩ := ops.2.2.2.2.2.1 P
  let ip {k : ℕ} {L : Submodule ℝ (Loc M r k)} (a b : L) := pair g G P a.val b.val
  have ads (b a) : ip b (D a) = ip (S b) a := by
    unfold ip
    rw [v.symmetric P b,ad,u.symmetric P a]
  have aqs (b z) : ip (Q z) b = ip z (T b) := by
    unfold ip
    rw [v.symmetric P (Q z),← aq,w.symmetric P (T b)]
  refine regularAndBounds D T S Q (D.comp R₀) (Q.comp R) E F Y X sep rellich
    ?_ ?_ ?_ ?_ C est
  · intro b a
    rw [F.eval,E.eval]
    exact (ads b a).symm
  · intro b z
    rw [Y.eval,E.eval,aq]
  · intro b
    refine ⟨R₀ (S b),fun f => ?_⟩
    rw [X.eval,F.eval,v.symmetric P _ b,u.symmetric P f]
    exact inverseTranspose S D R₀ ip ip ads (fun b a => ad a b) gr₀.1 gr₀.2.2 inv₀ b f
  · intro b
    refine ⟨R (T b),fun f => ?_⟩
    rw [X.eval,Y.eval,v.symmetric P _ b,w.symmetric P f]
    exact inverseTranspose T Q R ip ip (fun b z => (aq b z).symm) aqs gr.1 gr.2.2 inv b f
end

section
open scoped ENNReal
open Geometry Gauge Filter MeasureTheory
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 1000000

section
variable {r : ℕ} (G : StructureGroup r)

open Bootstrap.ProductEstimate
lemma lie_sum_bound {ι : Type} [Fintype ι] (a : ι → Mat r)
    (h : ∀ i, a i ∈ G.lie) (K : ℝ) (hk : ∀ i, Real.sqrt (G.inner (a i) (a i)) ≤ K) :
    Real.sqrt (G.inner (-∑ i, a i) (-∑ i, a i)) ≤ Fintype.card ι * K := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let b (i : ι) : G.lie := ⟨a i,h i⟩
  have he : (-(∑ i, b i)).val = -∑ i, a i := by simp [b]
  rw [← he]
  change ‖-∑ i, b i‖ ≤ _
  rw [norm_neg]
  exact (norm_sum_le _ _).trans (by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (show ∀ i ∈ Finset.univ, ‖b i‖ ≤ K from fun i _ => hk i)))

end

section
variable {r : ℕ} {G : StructureGroup r} {ι : Type} [Fintype ι]
  (nonneg : ∀ {a : Mat r}, a ∈ G.lie → 0 ≤ G.inner a a)
include nonneg

lemma tensor_entry (a : ι → ι → Mat r) (ha : ∀ i j, a i j ∈ G.lie) (i j : ι) :
    G.inner (a i j) (a i j) ≤ ∑ l, ∑ m, G.inner (a l m) (a l m) := by
  have h (l m : ι) (_ : m ∈ Finset.univ) := nonneg (ha l m)
  exact (Finset.single_le_sum (h i) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (h l)) (Finset.mem_univ i))

end

end

section
open scoped ENNReal
open Geometry Gauge
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
lemma traceInFrame {M : Manifold} {x : M} {r : ℕ} (g : RiemannianMetric M)
    (e : Frame M x) (h : ∀ v i, e.repr v i = g.g x (e i) v)
    (f : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] Mat r) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • f (basis x j) (basis x i)) =
      ∑ i, f (e i) (e i) := by
  have eq (v : Tangent M x) : sharp g x (g.g x v) = v := by
    apply Transport.Native.metric_ext g
    intro i
    rw [Transport.Native.sharp_basis,g.symm]
  have a (i) : f (e i) (e i) =
      ∑ j, ∑ k, (gram g x (basis x))⁻¹ j k •
        f (e.repr (basis x k) i • e i) (basis x j) := by
    conv_lhs => arg 2; rw [← eq (e i)]
    simp only [sharp,map_sum,map_smul,LinearMap.smul_apply,h,smul_smul]
  simp_rw [a]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.smul_sum,← LinearMap.sum_apply,← map_sum,e.sum_repr]

end

section
open scoped ENNReal
open Geometry Gauge Filter MeasureTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
section
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}
    {A : Loc M r 1} {p : ℝ} {P : ChartPartition M}
    {V : Submodule ℝ (Loc M r 1)} {W : Submodule ℝ (Loc M r k)}
    [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : IntegralMeasure g μ)

include hμ in
theorem extendFirstOrder (hp : 0 < p) (v : SectionMetric g G V) (w : SectionMetric g G W)
    (d : FibreMetric M V) (X : Completion g P G V (wOne g A P p G))
    (Y : Completion g P G W (lp g P p G)) (T : V →ₗ[ℝ] W)
    (split : ∀ b : V, wOne g A P p G b.val =
      lp g P p G b.val + d.size μ (ENNReal.ofReal p) b)
    (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ (b : V) (x : M), Real.sqrt (diagPair g G x (T b) (T b)) ≤ K * d.length b x) :
    ∃ t : X.space.E →L[ℝ] Y.space.E, ∀ b, t (X.inc b) = Y.inc (T b) := by
  let q := ENNReal.ofReal p
  refine ⟨(Y.inc.comp T).extendOfNorm X.inc,fun b =>
    LinearMap.extendOfNorm_eq (f := Y.inc.comp T) X.dense ⟨K,?_⟩ b⟩
  intro a
  rw [LinearMap.comp_apply,X.norm,Y.norm,split,bundleSize g μ hμ v P p hp,
    bundleSize g μ hμ w P p hp]
  have bd : (w.toMetric g).size μ q (T a) ≤ lpNorm (K • d.length a) q μ := by
    apply lpNorm_mono_real ((d.mem μ q a).const_smul K)
    intro x
    rw [Real.norm_of_nonneg (show 0 ≤ (w.toMetric g).length (T a) x from Real.sqrt_nonneg _)]
    exact bound a x
  refine bd.trans ?_
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) hk

end

end

section
open C601 Support.HodgeSquare Calculus.TensorEstimate Bootstrap.ProductEstimate
open scoped Matrix.Norms.Elementwise ENNReal
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {x : M} {o : Orientation M} {dim : M.dim = 4}
    (g : RiemannianMetric M)

lemma codiffInFrame (hA : PrincipalConnection B A) (b : forms B 1)
    {e : Frame M x} (he : orthonormal g x e) :
    val0 ((codiff g hA b).val x) x = -∑ i, nablaForm g A b x (e i) (e i) := by
  rw [val0,codiff_formula g hA b x x (B.covers x),adjoint_eq_trace,negativeTrace,
    ← traceInFrame g e (coord he) (nablaForm g A b x)]
  simp only [nabla_ext]

lemma codiffBound (hA : PrincipalConnection B A) (b : forms B 1) (x : M) :
    Real.sqrt (diagPair g G x (codiff g hA b) (codiff g hA b)) ≤
      M.dim * (derivativeMetric g hA).length b x := by
  obtain ⟨e,he⟩ := existsON g x
  rw [diagPair,pair0_eq,codiffInFrame g hA b he]
  change _ ≤ M.dim * Real.sqrt (derivativePair g A x b b)
  rw [derivativePair_on g A b b he]
  refine (lie_sum_bound G (fun i => nablaForm g A b x (e i) (e i))
    (fun i => nabla_mem g hA b _ _) (Real.sqrt (∑ j, ∑ i,
      G.inner (nablaForm g A b x (e i) (e j)) (nablaForm g A b x (e i) (e j)))) ?_).trans
    (le_of_eq (by rw [Fintype.card_fin]))
  intro i
  exact Real.sqrt_le_sqrt (tensor_entry (G := G) (fun h => inner_nonneg h)
    (fun j k => nablaForm g A b x (e k) (e j)) (fun _ _ => nabla_mem g hA b _ _) i i)

lemma projectionBound (u : forms B 2) (z : plusForms B g o dim)
    (x : M) (hz : z.val x x = project g o dim x r (u.val x x)) :
    diagPair g G x z z ≤ twoPair g G (u.val x x) (u.val x x) := by
  let v : forms B 2 := ⟨z.val,z.property.1⟩
  have eq : twoPair g G (v.val x x) (v.val x x) = twoPair g G (u.val x x) (v.val x x) := by
    have h : v.val x x = project g o dim x r (u.val x x) := hz
    exact (congrArg (fun a => twoPair g G a (v.val x x)) h).trans
      (project_pair G (star_pair (dim := dim) G (star_spec g o dim (u.val x x))
        (show SD g o dim (v.val x x) from z.property.2 x x (B.covers x))))
  have sym := diagPair_symm g G x u v ((u.property.1.1 x).2 x (B.covers x))
    ((v.property.1.1 x).2 x (B.covers x))
  rw [diagPair,diagPair,pair2_eq,pair2_eq] at sym
  have pos := (two_square g (u-v) x).1
  rw [diagPair,pair2_eq]
  change twoPair g G (v.val x x) (v.val x x) ≤ _
  obtain ⟨e,he⟩ := existsON g x
  simp only [twoPair_on G he,Submodule.coe_sub,Pi.sub_apply,sub_apply,map_sub,LinearMap.sub_apply,
    Finset.sum_sub_distrib,mul_sub] at pos eq sym ⊢
  linarith

lemma dPlusBound (o : Orientation M) (dim : M.dim = 4) (hA : PrincipalConnection B A)
    (b : forms B 1) (x : M) :
    Real.sqrt (diagPair g G x (dPlus g o dim hA b) (dPlus g o dim hA b)) ≤
      Real.sqrt 2 * (derivativeMetric g hA).length b x := by
  obtain ⟨e,he⟩ := existsON g x
  have d (v w : Tangent M x) : (curl hA b).val x x ![v,w] =
      nablaForm g A b x v w - nablaForm g A b x w v := by
    rw [curl_eq hA b x x (B.covers x),dA_covMat,nabla_ext,nabla_ext]
    simp only [covOne,nabla,ext_self,Matrix.cons_val_zero,Matrix.cons_val_one,
      TensorCalculus.coordinate_symmetry g x v w]
    abel
  refine (Real.sqrt_le_sqrt (projectionBound g (curl hA b) (dPlus g o dim hA b) x rfl)).trans ?_
  change _ ≤ Real.sqrt 2 * Real.sqrt (derivativePair g A x b b)
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),derivativePair_on g A b b he,twoPair_on G he]
  simp_rw [d]
  conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
  exact Real.sqrt_le_sqrt (alternating_bound (G := G) (fun i j => nablaForm g A b x (e i) (e j))
    (fun _ _ => nabla_mem g hA b _ _))
end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
    {A : Loc M r 1} {g : RiemannianMetric M} {P : ChartPartition M} {p : ℝ}
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}

/-- The smooth reconstruction has the prescribed two derivatives modulo
harmonics. The product norm controls each of the two forcing terms. -/
theorem reconstructionEstimate
    (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) (R₀ : U →ₗ[ℝ] U)
    (td : ∀ u, T (D u) = 0) (sq : ∀ z, S (Q z) = 0)
    (gr : Green T Q R) (gr₀ : ∀ u, D (u - S (D (R₀ u))) = 0)
    (est : ResidualBound G g A D T S Q) (hp : 2 < p)
    (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G)) :
    ∃ C : ℝ, ∀ b : V × U × W,
      let a := reconstruction S T (D.comp R₀) (Q.comp R) b
      ‖X.inc a‖ ≤ C * (‖(E.inc b.1,F.inc b.2.1,Y.inc b.2.2)‖ + ‖E.inc a‖) := by
  obtain ⟨C,hC,h⟩ := est P p hp
  refine ⟨C*2,?_⟩
  rintro ⟨b,u,z⟩ a
  have ea : a = b + D (R₀ (u - S b)) + Q (R (z - T b)) := rfl
  have hu : D (u - S a) = 0 := by
    rw [ea,map_add,map_add,sq,add_zero,← sub_sub,gr₀]
  have hz : Q (z - T a) = 0 := by
    rw [ea,map_add,map_add,td,add_zero,← sub_sub,gr.2.2]
  have bd := h a u z hu hz
  rw [← X.norm,← E.norm,← F.norm,← Y.norm] at bd
  refine bd.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  change ‖E.inc a‖ + ‖F.inc u‖ + ‖Y.inc z‖ ≤ 2 * (‖(E.inc b,F.inc u,Y.inc z)‖ + ‖E.inc a‖)
  simp only [Prod.norm_def]
  have h₁ := le_max_right ‖E.inc b‖ (max ‖F.inc u‖ ‖Y.inc z‖)
  linarith [le_max_left ‖F.inc u‖ ‖Y.inc z‖,le_max_right ‖F.inc u‖ ‖Y.inc z‖,norm_nonneg (E.inc a)]

/-- Analytic inverse and harmonic projections in a fixed Sobolev scale. -/
structure SliceInverse (g : RiemannianMetric M) (A : Loc M r 1) (P : ChartPartition M) (p : ℝ)
    (G : StructureGroup r) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) where
  X : Completion g P G V (wOne g A P p G)
  Y : Completion g P G W (lp g P p G)
  F : Completion g P G U (lp g P p G)
  s : X.space.E →L[ℝ] F.space.E
  t : X.space.E →L[ℝ] Y.space.E
  L : Y.space.E →L[ℝ] X.space.E
  proj : X.space.E →L[ℝ] (LinearMap.ker T ⊓ LinearMap.ker S).map X.inc
  π : Y.space.E →L[ℝ] (LinearMap.ker Q).map Y.inc
  ext : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b)
  green : ∀ z, L (Y.inc z) = X.inc (Q (R z))
  kerProj : ∀ b, proj b = 0 ↔ ∀ v ∈ LinearMap.ker T ⊓ LinearMap.ker S, X.test v b = 0
  kerPi : ∀ z, π z = 0 ↔ ∀ w ∈ LinearMap.ker Q, Y.test w z = 0
  fixes : ∀ h, proj h.val = h
  right : ∀ z, proj (L z) = 0 ∧ s (L z) = 0 ∧ t (L z) + (π z).val = z
  left : ∀ b, s b = 0 → L (t b) = b - (proj b).val

/-- Restrict to the Coulomb slice perpendicular to the middle harmonic forms,
and to the orthogonal complement of the terminal harmonic forms. -/
theorem SliceInverse.isomorphism
    {T : V →ₗ[ℝ] W} {S : V →ₗ[ℝ] U} {Q : W →ₗ[ℝ] V} {R : W →ₗ[ℝ] W}
    (d : SliceInverse g A P p G T S Q R) :
    let X₀ := LinearMap.ker d.s.toLinearMap ⊓ LinearMap.ker d.proj.toLinearMap
    let Y₀ := LinearMap.ker d.π.toLinearMap
    ∃ e : X₀ ≃L[ℝ] Y₀, (∀ b, (e b).val = d.t b.val) ∧
      ∀ z, (e.symm z).val = d.L z.val := by
  intro X₀ Y₀
  have left (b) (hb : b ∈ X₀) : d.L (d.t b) = b := by
    have hp : d.proj b = 0 := hb.2
    rw [d.left b hb.1,hp,Submodule.coe_zero,sub_zero]
  have right (z) (hz : z ∈ Y₀) : d.t (d.L z) = z := by
    have hp : d.π z = 0 := hz
    simpa only [hp,Submodule.coe_zero,add_zero] using (d.right z).2.2
  have maps (b) (hb : b ∈ X₀) : d.t b ∈ Y₀ := by
    apply Subtype.ext (a1 := d.π (d.t b)) (a2 := 0)
    have h := (d.right (d.t b)).2.2
    rw [left b hb] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  let t : X₀ →L[ℝ] Y₀ := d.t.restrict maps
  let l : Y₀ →L[ℝ] X₀ := d.L.restrict fun z _ => ⟨(d.right z).2.1,(d.right z).1⟩
  exact ⟨ContinuousLinearEquiv.equivOfInverse t l
    (fun b => Subtype.ext (left b.val b.property)) (fun z => Subtype.ext (right z.val z.property)),
    fun _ => rfl,fun _ => rfl⟩

end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4}
    {g : RiemannianMetric M} {P : ChartPartition M} {p : ℝ}
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}

/-- Both weak regularity and the bounded inverse use the same reconstruction.
Formal adjointness gives the orthogonality identities on smooth inputs. -/
theorem inverseOfResidual (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U)
    (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) (R₀ : U →ₗ[ℝ] U)
    (ops : Operators B g o dim A D T S Q) (sq : ∀ z, S (Q z) = 0)
    (gr : Green T Q R) (inv : ∀ b, T (Q (R (T b))) = T b)
    (gr₀ : (∀ u, R₀ u ∈ LinearMap.range S) ∧ (∀ u, D u = 0 → R₀ u = 0) ∧
      ∀ u, D (u - S (D (R₀ u))) = 0) (inv₀ : ∀ b, S (D (R₀ (S b))) = S b)
    (u : SectionMetric g G U) (v : SectionMetric g G V) (w : SectionMetric g G W)
    (est : ResidualBound G g A D T S Q) (hp : 2 < p)
    (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G))
    (sep : ∀ b, (∀ a, E.test a b = 0) → b = 0)
    (posV : ∀ b : V, pair g G P b.val b.val = 0 → b = 0)
    (posW : ∀ z : W, pair g G P z.val z.val = 0 → z = 0)
    (s : X.space.E →L[ℝ] F.space.E) (t : X.space.E →L[ℝ] Y.space.E)
    (ext : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b)) :
    Regular g A P p (G := G) D Q ∧ Nonempty (SliceInverse g A P p G T S Q R) := by
  obtain ⟨hK,compact,mem⟩ := sectionRellich hc B g o dim A asd P p hp V ops.2.1 E
  have td := ops.2.2.2.2.2.2.1
  obtain ⟨C,h⟩ := reconstructionEstimate D T S Q R R₀ td sq gr gr₀.2.2 est hp E F Y X
  obtain ⟨reg,C',bound,bound₀⟩ := regularOfSmoothEstimate D T S Q R R₀ ops gr inv gr₀ inv₀
    u v w E F Y X sep ⟨hK,compact,fun b hb => mem b (by rwa [X.norm] at hb)⟩ C h
  obtain ⟨ad,aq⟩ := ops.2.2.2.2.2.1 P
  obtain ⟨finH,finK⟩ := ops.2.2.2.2.2.2.2
  obtain ⟨L,proj,π,e,e₁,e₂,fixes,right,left⟩ := extendInverse D T S Q R R₀ X Y F s t
    ext gr inv inv₀ td sq ⟨C',bound⟩ ⟨C',bound₀⟩ finH finK (fun b _ => posV b)
    (fun z _ => posW z)
    (by
      intro b hb z
      rw [X.eval,v.symmetric P,← aq,LinearMap.mem_ker.mp hb.1]
      exact (zeroPair P _).1)
    (by
      intro b hb a
      rw [X.eval,ad,LinearMap.mem_ker.mp hb.2]
      exact (zeroPair P _).2)
    (by
      intro z hz b
      rw [Y.eval,aq,LinearMap.mem_ker.mp hz]
      exact (zeroPair P _).2)
  exact ⟨reg,⟨⟨X,Y,F,s,t,L,proj,π,ext,e,e₁,e₂,fixes,right,left⟩⟩⟩

local instance linearMeas (M : Manifold) : MeasurableSpace M := borel M
local instance linearBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- The linear part holds for every finite real exponent above two.
The smooth Green operator is chosen before the partition and the exponent. -/
theorem boundedSliceInverse (hc : Closed M) (asd : AntiSelfDual B g o dim A) :
    let D := grad asd.1
    let S := codiff g asd.1
    let T := dPlus g o dim asd.1
    let Q := plusAdjoint g o dim asd.1
    Operators B g o dim A D T S Q ∧
    ∃ R : plusForms B g o dim →ₗ[ℝ] plusForms B g o dim,
      Green T Q R ∧ (∀ b, T (Q (R (T b))) = T b) ∧
      ∀ (P : ChartPartition M) (p : ℝ), 2 < p →
        Regular g A P p (G := G) D Q ∧ Nonempty (SliceInverse g A P p G T S Q R) := by
  intro D S T Q
  obtain ⟨ops,sq,R,R₀,gr,inv,gr₀,inv₀⟩ := smoothInverses hc asd
  refine ⟨ops,R,gr,inv,?_⟩
  intro P p hp
  letI := hc.1
  have pos : 0 < p := by linarith
  obtain ⟨μ,fin,op,hμ⟩ := riemannianMeasure hc g
  obtain ⟨u,v,w⟩ := formMetrics g hc B o dim
  obtain ⟨E,F,Y,X,sep,_⟩ := deformationSpaces hc asd P p hp
  have split := splitNorm g μ hμ P asd.1 p pos
  obtain ⟨s,hs⟩ := extendFirstOrder μ hμ pos v u (derivativeMetric g asd.1) X F S split
    M.dim (by positivity) (codiffBound g asd.1)
  obtain ⟨t,ht⟩ := extendFirstOrder μ hμ pos v w (derivativeMetric g asd.1) X Y T split
    (Real.sqrt 2) (Real.sqrt_nonneg _) (dPlusBound g o dim asd.1)
  exact inverseOfResidual hc asd D T S Q R R₀ ops sq gr inv gr₀ inv₀ u v w
    (smoothResidualEstimate hc asd) hp E F Y X sep (pair_sep g μ hμ v P) (pair_sep g μ hμ w P)
    s t (fun b => ⟨hs b,ht b⟩)
end

section
variable {V X : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X]

/-- Extend the symmetry of smooth forms, keeping track of its restriction
to the image of a preserved space of harmonic forms. -/
theorem extendSymmetry (i : V →ₗ[ℝ] X) (dense : DenseRange i) (H : Submodule ℝ V)
    (e : V ≃ₗ[ℝ] V) (norm : ∀ b, ‖i (e b)‖ = ‖i b‖) (inv : ∀ b, e b ∈ H ↔ b ∈ H) :
    ∃ (v : X ≃ₗᵢ[ℝ] X) (u : H.map i ≃ₗᵢ[ℝ] H.map i),
      (∀ b, v (i b) = i (e b)) ∧ ∀ h, (u h).val = v h.val := by
  let v := e.extendOfIsometry i i dense dense norm
  have hv : ∀ b, v (i b) = i (e b) := e.extendOfIsometry_eq i i dense dense norm
  let J := H.map i
  have eq : J.map (v : X →ₗ[ℝ] X) = J := by
    ext x
    constructor
    · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨e b,(inv b).mpr hb,(hv b).symm⟩
    · rintro ⟨b,hb,rfl⟩
      have m := (inv (e.symm b)).mp (by simpa using hb)
      exact ⟨_,⟨_,m,rfl⟩,(hv _).trans (by rw [e.apply_symm_apply])⟩
  exact ⟨v,(v.submoduleMap J).trans (LinearIsometryEquiv.ofEq _ _ eq),hv,fun _ => rfl⟩

end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4}
    {g : RiemannianMetric M} {P : ChartPartition M} {p : ℝ}
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}

/-- Commutation with the inverse follows from uniqueness on the
coexact subspace and the harmonic residual equation. -/
lemma coexactEquivariance (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W)
    (gr : Green T Q R) (inv : ∀ b, T (Q (R (T b))) = T b)
    (coex : ∀ z, T (Q z) = 0 → Q z = 0)
    (v : V ≃ₗ[ℝ] V) (w : W ≃ₗ[ℝ] W)
    (et : ∀ b, T (v b) = w (T b)) (eq : ∀ z, Q (w z) = v (Q z)) (z : W) :
    Q (R (w z)) = v (Q (R z)) := by
  have h : Q (w z - T (Q (w (R z)))) = 0 := by
    rw [eq,et,← map_sub,eq,gr.2.2,map_zero]
  have k := gr.2.1 _ h
  rw [map_sub] at k
  rw [← eq,← sub_eq_zero,← map_sub]
  exact coex _ (by rw [map_sub,map_sub,sub_eq_zero.mp k,inv,sub_self])

end

section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4}
    {g : RiemannianMetric M} {P : ChartPartition M} {p : ℝ}
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}

set_option maxHeartbeats 2000000 in
/-- The harmonic projection is the residual of the right inverse.
Consequently the projected quadratic equations are equivariant on the
whole completion as soon as they are equivariant on smooth forms. -/
theorem SliceInverse.equivariant
    {D : U →ₗ[ℝ] V} {T : V →ₗ[ℝ] W} {S : V →ₗ[ℝ] U}
    {Q : W →ₗ[ℝ] V} {R : W →ₗ[ℝ] W}
    (d : SliceInverse g A P p G T S Q R)
    (gr : Green T Q R) (inv : ∀ b, T (Q (R (T b))) = T b)
    (coex : ∀ z, T (Q z) = 0 → Q z = 0)
    (par : ParallelAction B g o dim A D S T Q) (hp : 2 < p) (h4 : p < 4)
    (N : d.X.space.E →L[ℝ] d.X.space.E →L[ℝ] d.Y.space.E)
    (diag : ∀ b, ∃ z, N (d.X.inc b) (d.X.inc b) = d.Y.inc z ∧
      Quadratic B g o dim b.val z.val)
    (uniq : ∀ (b : V) (z w : W), Quadratic B g o dim b.val z.val →
      Quadratic B g o dim b.val w.val → z = w) :
    let J := (LinearMap.ker T ⊓ LinearMap.ker S).map d.X.inc
    let I := (LinearMap.ker Q).map d.Y.inc
    ∀ σ, Stabilizes B A σ →
      ∃ (u : J ≃ₗᵢ[ℝ] J) (v : d.X.space.E ≃ₗᵢ[ℝ] d.X.space.E) (w : I ≃ₗᵢ[ℝ] I),
        (∀ h : J, (u h).val = v h.val) ∧
        (∀ b, d.L (N (v b) (v b)) = v (d.L (N b b))) ∧
        (∀ b, d.π (N (v b) (v b)) = w (d.π (N b b))) ∧
        (∀ a b, d.X.inc b = v (d.X.inc a) → Conj B σ a.val b.val) ∧
        (∀ z z' (k : I), d.Y.inc z = k.val → d.Y.inc z' = (w k).val → Conj B σ z.val z'.val) := by
  intro J I σ hσ
  obtain ⟨e₀,e₁,e₂,_,pres₁,pres₂,norm,_,es,et,eq,quad⟩ := par P p hp h4 σ hσ
  obtain ⟨v,u,hv,hu⟩ := extendSymmetry d.X.inc d.X.dense (LinearMap.ker T ⊓ LinearMap.ker S)
    e₁ (fun b => by rw [d.X.norm,d.X.norm,norm]) (by
      intro b
      simp only [Submodule.mem_inf,LinearMap.mem_ker,et,es,e₂.map_eq_zero_iff,e₀.map_eq_zero_iff])
  obtain ⟨y,w,hy,hw⟩ := extendSymmetry d.Y.inc d.Y.dense (LinearMap.ker Q)
    e₂ (fun z => by rw [d.Y.norm,d.Y.norm,pres₂.2.2]) (by
      intro z
      rw [LinearMap.mem_ker,LinearMap.mem_ker,eq,e₁.map_eq_zero_iff])
  have hN (b : V) : N (v (d.X.inc b)) (v (d.X.inc b)) = y (N (d.X.inc b) (d.X.inc b)) := by
    obtain ⟨z,ez,hz⟩ := diag b
    obtain ⟨z',ez',hz'⟩ := diag (e₁ b)
    rw [hv,ez,ez',hy,uniq _ z' _ hz' (quad b z hz)]
  have act := coexactEquivariance T Q R gr inv coex e₁ e₂ et eq
  have residual (z : W) :
      (d.π (d.Y.inc z)).val = d.Y.inc z - d.Y.inc (T (Q (R z))) := by
    have h := (d.right (d.Y.inc z)).2.2
    rw [d.green,(d.ext _).2] at h
    exact eq_sub_of_add_eq' h
  refine ⟨u,v,w,hu,?_,?_,?_,?_⟩
  · intro b
    refine d.X.dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) b
    rintro _ ⟨a,rfl⟩
    obtain ⟨z,ez,_⟩ := diag a
    rw [hN,ez,hy,d.green,d.green,hv,act]
  · intro b
    refine d.X.dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) b
    rintro _ ⟨a,rfl⟩
    obtain ⟨z,ez,_⟩ := diag a
    apply Subtype.ext
    rw [hN,ez,hw,hy,residual,residual,map_sub,hy,hy,act,et]
  · intro a b h
    rw [hv] at h
    rw [d.X.inj h]
    exact pres₁.1 a
  · intro z z' k hz hz'
    rw [hw,← hz,hy] at hz'
    rw [d.Y.inj hz']
    exact pres₂.1 z
end

section
open Bootstrap.ProductEstimate
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4}
    {g : RiemannianMetric M} {P : ChartPartition M} {p : ℝ}

lemma quadraticUnique (b : forms B 1) (z w : plusForms B g o dim)
    (hz : Quadratic B g o dim b.val z.val)
    (hw : Quadratic B g o dim b.val w.val) : z = w := by
  apply projected_unique
  intro i x hx
  obtain ⟨f,m,s,e⟩ := hz i x hx
  obtain ⟨f',m',s',e'⟩ := hw i x hx
  exact ⟨f,f',m,m',s,s',fun v => (e v).trans (e' v).symm⟩

set_option maxHeartbeats 2500000 in
/-- Solve the projected equation on a stabilizer-invariant ball.
Regularity is applied to the entire family, allowing nonzero harmonic forcing. -/
theorem obstructionGraph (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hp : 2 < p) (h4 : p < 4) (R : plusForms B g o dim →ₗ[ℝ] plusForms B g o dim) :
    let D := grad asd.1
    let S := codiff g asd.1
    let T := dPlus g o dim asd.1
    let Q := plusAdjoint g o dim asd.1
    Operators B g o dim A D T S Q → Green T Q R → (∀ b, T (Q (R (T b))) = T b) →
    (∀ q, 2 < q → Regular g A P q (G := G) D Q) →
    SliceInverse g A P p G T S Q R → Graph B g o dim A P p T S Q R := by
  intro D S T Q ops gr inv reg d
  obtain ⟨N,eN⟩ := liftProduct hc asd hp hp (Bootstrap.gain_gt hp).le d.X d.Y
  have diag (b) : ∃ z, N (d.X.inc b) (d.X.inc b) = d.Y.inc z ∧
      Quadratic B g o dim b.val z.val :=
    ⟨_,eN b b,fun _ _ hx => quadraticPlus_formula g o dim asd.1 b hx⟩
  have curv (b) : d.t (d.X.inc b) + N (d.X.inc b) (d.X.inc b) = 0 ↔
      AntiSelfDual B g o dim (A + b.val) := by
    rw [(d.ext b).2,eN,← map_add,← map_zero d.Y.inc,d.Y.inj.eq_iff]
    exact curvatureCriterion asd b
  letI : FiniteDimensional ℝ (LinearMap.ker T ⊓ LinearMap.ker S : Submodule ℝ (forms B 1)) :=
    ops.2.2.2.2.2.2.2.1
  refine graphOfAnalysis T S Q R d.X d.Y d.F d.s d.t d.L N d.ext d.green diag curv
    (FiniteDimensional.complete ℝ _) d.proj d.π d.kerProj d.kerPi d.fixes d.right d.left ?_ ?_
  · exact d.equivariant gr inv (coexact_closed hc g o dim asd.1)
      (parallelAction hc asd) hp h4 N diag quadraticUnique
  · exact familyBootstrap hc B g o dim A asd _ _ _ D T S Q ops P reg p hp h4
      d.X d.Y d.F d.s d.t N d.ext diag
end

/-- The ASD obstruction map, with its bounded slice inverse, vanishing
first jet, equivariance, local uniqueness and jointly smooth representatives. -/
theorem asdObstruction : result := by
  intro M hc r G B g o dim A asd
  obtain ⟨ops,R,gr,inv,est⟩ := boundedSliceInverse hc asd
  refine ⟨forms B 0,forms B 1,plusForms B g o dim,grad asd.1,dPlus g o dim asd.1,
    codiff g asd.1,plusAdjoint g o dim asd.1,R,ops,gr,?_⟩
  intro P p hp
  obtain ⟨reg,⟨d⟩⟩ := est P p hp
  exact ⟨reg,fun h4 => obstructionGraph hc asd hp h4 R ops gr inv (fun q hq => (est P q hq).1) d⟩

end IndexGeometry.GEO12.ASD.Obstruction
