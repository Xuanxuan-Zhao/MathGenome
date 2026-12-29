import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryHigherDerivatives
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryGraphEquation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_LINEAR_HOELDER

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace ContDiff
namespace A056.StationaryGraph
variable {m : ℕ}
open Disk

lemma partial_regular {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E m → F} {x : E m} {n : ℕ} (hf : ContDiffAt ℝ (↑n + 1) f x) (i : Fin m) :
    ContDiffAt ℝ n (partialD f i) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma grad_regular {u : E m → ℝ} {x : E m} {n : ℕ}
    (hu : ContDiffAt ℝ (↑n + 1) u x) : ContDiffAt ℝ n (grad u) x :=
  (contDiffAt_piLp 2).mpr fun i => partial_regular hu i

lemma grad_partial {u : E m → ℝ} {x : E m}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    partialD (grad u) i x = grad (partialD u i) x := by
  have hg := (grad_regular (n := 1) (by norm_num; exact hu : ContDiffAt ℝ (↑(1:ℕ)+1) u x))
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (j : Fin m) :
      fderiv ℝ (partialD u j) x = _ :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1:ℝ)) x)).fderiv
  ext j
  have hcomp : fderiv ℝ (partialD u j) x = _ :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (grad u x) j).comp x
      (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (partialD u j) x = _ at hcomp
  rw [he] at hcomp
  change ((PiLp.proj 2 (fun _ : Fin m => ℝ) j : E m →L[ℝ] ℝ).comp
    (fderiv ℝ (grad u) x)) (EuclideanSpace.single i 1) =
    fderiv ℝ (partialD u i) x (EuclideanSpace.single j 1)
  rw [← hcomp, he]
  simpa using hu.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

/-- Tests of class C¹ allow the use of the quotient itself in the energy test. -/
def DivFree (D : Disk m) (G : E m → E m) : Prop :=
  ∀ φ : E m → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D.domain →
    (∫ x, ⟪G x, grad φ x⟫_ℝ) = 0

lemma DivFree.shift {D : Disk m} {G : E m → E m} (h : DivFree D G)
    {φ : E m → ℝ} (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (a : E m) (ha : ∀ x ∈ tsupport φ, x+a ∈ D.domain) :
    (∫ x in tsupport φ, ⟪G (x+a), grad φ x⟫_ℝ) = 0 := by
  let ψ := φ ∘ (Homeomorph.addRight (-a))
  have ht : tsupport ψ ⊆ D.domain := by
    intro x hx
    have hh : x + -a ∈ tsupport φ :=
      (closure_minimal (s := Function.support ψ)
        (t := (fun y => y + -a) ⁻¹' tsupport φ)
        (fun _ hy => subset_tsupport φ hy) ((isClosed_tsupport φ).preimage (by fun_prop))) hx
    simpa using ha _ hh
  have hz := h ψ (hc.comp (contDiff_id.add contDiff_const))
    (hk.comp_homeomorph _) ht
  rw [← integral_add_right_eq_self (μ := volume) (fun x => ⟪G x, grad ψ x⟫_ℝ) a] at hz
  have he (x) : grad ψ (x+a) = grad φ x := by
    change grad (fun y => φ (y + -a)) (x+a) = _
    rw [grad_shift (hc.differentiable one_ne_zero _), add_neg_cancel_right]
  simp_rw [he] at hz
  rw [test_restrict (fun x => G (x+a)) Subset.rfl]
  exact hz

lemma DivFree.partial {D : Disk m} {G : E m → E m} (h : DivFree D G)
    (hG : ∀ x ∈ D.domain, ContDiffAt ℝ 1 G x) (i : Fin m) :
    DivFree D (partialD G i) := by
  intro φ hc hk hs
  let e : E m := EuclideanSpace.single i 1
  let f := fun (t : ℝ) x => ⟪G (x+t • e),grad φ x⟫_ℝ
  let g := fun (t : ℝ) x => ⟪partialD G i (x+t • e),grad φ x⟫_ℝ
  have hp : Continuous (grad φ) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  have hd (x) (hx : x ∈ D.domain) : ContinuousAt (partialD G i) x :=
    ((hG x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hK : IsCompact (tsupport φ) := hk
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := g 0) (by
    simp only [g, zero_smul, add_zero]
    exact fun x hx => ((hd _ (hs hx)).inner hp.continuousAt).continuousWithinAt)
  let S := {t : ℝ | ∀ x ∈ tsupport φ, x+t • e ∈ D.domain ∧ ‖g t x‖ ≤ M+1}
  have hS : S ∈ 𝓝 (0:ℝ) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have ht : Tendsto (fun z : ℝ × E m => z.2+z.1 • e) (𝓝 (0,x)) (𝓝 x) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun z : ℝ × E m => z.2+z.1 • e) (0,x) by fun_prop)
    have hg : ContinuousAt (fun z : ℝ × E m => g z.1 z.2) (0,x) := by
      unfold ContinuousAt
      simp only [g, zero_smul, add_zero]
      exact ((hd x (hs hx)).tendsto.comp ht).inner (hp.continuousAt.tendsto.comp continuousAt_snd)
    exact (ht.eventually (Metric.isOpen_ball.mem_nhds (hs hx))).and
      ((hg.norm.eventually (gt_mem_nhds (show ‖g 0 x‖ < M + 1 by linarith [hM x hx]))).mono
        fun _ hh => hh.le)
  have hi (t) (ht : t ∈ S) : IntegrableOn (f t) (tsupport φ) := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    exact (((hG _ (ht x hx).1).continuousAt.comp (f := fun y => y+t • e)
      (by fun_prop)).inner hp.continuousAt).continuousWithinAt
  have hm := ae_restrict_mem (μ := volume) (isClosed_tsupport φ).measurableSet
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (μ := volume.restrict (tsupport φ)) (bound := fun _ => M+1) hS
    (eventually_of_mem hS fun t ht => (hi t ht).aestronglyMeasurable)
    (hi 0 (mem_of_mem_nhds hS))
    (show IntegrableOn (g 0) (tsupport φ) from by
      apply ContinuousOn.integrableOn_compact hk
      simp only [g, zero_smul, add_zero]
      exact fun x hx => ((hd _ (hs hx)).inner hp.continuousAt).continuousWithinAt).aestronglyMeasurable
    (hm.mono fun x hx t ht => (ht x hx).2)
    (ContinuousOn.integrableOn_compact hk continuousOn_const)
    (hm.mono fun x hx t ht => by
      have he : HasDerivAt (fun s : ℝ => x + s • e) e t := by
        simpa using (((hasDerivAt_id' t).smul_const e).const_add x)
      have hh := ((hG _ (ht x hx).1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t he
      simpa [f,g,partialD,e] using hh.inner ℝ (hasDerivAt_const t (grad φ x)))
  have hz : (fun t => ∫ x in tsupport φ, f t x) =ᶠ[𝓝 0] fun _ => 0 :=
    eventually_of_mem hS fun t ht => h.shift hc hk _ (fun x hx => (ht x hx).1)
  have he := H.2.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz)
  rw [← test_restrict _ Subset.rfl]
  simpa [g] using he

lemma grad_int {D : Disk m} {G : E m → E m} (hG : ContinuousOn G D.domain)
    {φ : E m → ℝ} (hφ : D.IsTest φ) :
    Integrable (fun x => ⟪G x, grad φ x⟫_ℝ) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact ContinuousOn.integrableOn_compact hφ.2.1 ((hG.mono hφ.2.2).inner
      (fun _ _ => (grad_cont (hφ.1.contDiffAt.of_le (by simp))).continuousWithinAt))
  · intro x hx
    by_contra hn
    exact hx (by simp [grad_off hn])

lemma partials_regular {u : E m → ℝ} {x : E m} (l : List (Fin m)) (n : ℕ)
    (hu : ContDiffAt ℝ (↑(n + l.length)) u x) :
    ContDiffAt ℝ n (partials u l) x := by
  induction l generalizing n with
  | nil => simpa [partials] using hu
  | cons i l ih =>
    rw [partials]
    apply partial_regular
    rw [← Nat.cast_succ]
    exact ih (n+1) (by simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using hu)

lemma matrix_regular {u : E m → ℝ} {x : E m} {n : ℕ}
    (hu : ContDiffAt ℝ (↑n + 1) u x) : ContDiffAt ℝ n (matrixField u) x :=
  (flux_smooth.fderiv_right (m := ↑n) (by simp)).contDiffAt.comp x (grad_regular hu)

lemma forcing_regular {u : E m → ℝ} {x : E m} (l : List (Fin m)) (n : ℕ)
    (hu : ContDiffAt ℝ (↑(n + l.length)) u x) :
    ContDiffAt ℝ n (forcing u l) x := by
  induction l generalizing n with
  | nil => rw [forcing]; exact contDiffAt_const
  | cons i l ih =>
    cases l with
    | nil => rw [forcing]; exact contDiffAt_const
    | cons j l =>
      have h : ContDiffAt ℝ (↑(n+1+(j::l).length)) u x := by
        rw [show n+1+(j::l).length = n+(i::j::l).length by simp; omega]
        exact hu
      rw [forcing]
      apply ContDiffAt.sub
      · apply partial_regular
        rw [← Nat.cast_succ]
        exact ih (n+1) h
      · apply ContDiffAt.clm_apply
        · apply partial_regular
          rw [← Nat.cast_succ]
          apply matrix_regular
          rw [← Nat.cast_succ]
          exact h.of_le (Nat.cast_le.mpr (by simp))
        · apply grad_regular
          rw [← Nat.cast_succ]
          exact partials_regular _ _ h

def residual (u : E m → ℝ) (l : List (Fin m)) (x : E m) :=
  matrixField u x (grad (partials u l) x) - forcing u l x

lemma residual_first {u : E m → ℝ} {x : E m} (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    residual u [i] x = partialD (flux ∘ grad u) i x := by
  have hg := (grad_regular (n := 1) (u := u) (x := x) (by norm_num; exact hu))
  unfold residual
  rw [forcing, Pi.zero_apply, sub_zero, partials, partials, ← grad_partial hu]
  unfold partialD
  rw [fderiv_comp x (ellipticity _).1 (hg.differentiableAt (by simp))]
  rfl

lemma residual_step {u : E m → ℝ} {x : E m} (i j : Fin m) (l : List (Fin m))
    (hu : ContDiffAt ℝ (↑(2+(j::l).length)) u x) :
    residual u (i::j::l) x = partialD (residual u (j::l)) i x := by
  have h2 : ContDiffAt ℝ 2 (partials u (j::l)) x := by
    simpa using partials_regular (j::l) 2 hu
  have hg := grad_regular (u := partials u (j::l)) (x := x) (n := 1) (by norm_num; exact h2)
  have hA := matrix_regular (u := u) (x := x) (n := 1)
    (hu.of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by simp)))
  have hF := forcing_regular (u := u) (x := x) (j::l) 1
    (hu.of_le (Nat.cast_le.mpr (by omega)))
  have hd := (((hA.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hg.differentiableAt (by simp)).hasFDerivAt).sub
      (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold residual
  rw [partials, forcing, ← grad_partial h2]
  unfold partialD
  erw [hd]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

lemma DivFree.congr {D : Disk m} {G H : E m → E m} (h : DivFree D G)
    (he : EqOn H G D.domain) : DivFree D H := by
  intro φ hc hk hs
  rw [← test_restrict H hs, ← h φ hc hk hs, ← test_restrict G hs]
  exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    fun x hx => by rw [he hx]

lemma residual_free {D : Disk m} {u : E m → ℝ} (hw : WeakEquation D u)
    (l : List (Fin m)) (hl : 1 ≤ l.length)
    (hu : ∀ x ∈ D.domain, ContDiffAt ℝ (↑(l.length + 1)) u x) :
    DivFree D (residual u l) := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    cases l with
    | nil =>
      have h2 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ 2 u x := by
        convert hu x hx using 1
      have h : DivFree D (flux ∘ grad u) := by
        intro φ hc hk hs
        rw [← test_restrict _ hs]
        exact hw φ hc hk hs
      apply DivFree.congr (h.partial _ i)
      · exact fun x hx => residual_first (h2 x hx) i
      · intro x hx
        apply (flux_smooth.contDiffAt.of_le (by simp)).comp
        simpa using grad_regular (u := u) (x := x) (n := 1) (by norm_num; exact h2 x hx)
    | cons j l =>
      have h2 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ (↑(2+(j::l).length)) u x := by
        rw [show 2+(j::l).length = (i::j::l).length+1 by simp; omega]
        exact hu x hx
      have h1 (x) (hx : x ∈ D.domain) := (h2 x hx).of_le
        (Nat.cast_le.mpr (show 1+(j::l).length ≤ 2+(j::l).length by omega))
      have h := ih (by simp) (fun x hx => by rw [Nat.add_comm]; exact h1 x hx)
      apply DivFree.congr (h.partial _ i)
      · exact fun x hx => residual_step i j l (h2 x hx)
      · intro x hx
        have ha := matrix_regular (u := u) (x := x) (n := 1)
          ((h2 x hx).of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by simp)))
        have hg := grad_regular (u := partials u (j::l)) (x := x) (n := 1)
          (by rw [← Nat.cast_succ]; exact partials_regular _ 2 (h2 x hx))
        exact (ha.clm_apply hg).sub (forcing_regular _ 1 (h1 x hx))

theorem differentiated_equation {D : Disk m} {u : E m → ℝ} (hw : WeakEquation D u)
    (l : List (Fin m)) (hl : 1 ≤ l.length)
    (hu : ContDiffOn ℝ (↑(l.length + 1)) u D.domain)
    (φ : E m → ℝ) (hφ : D.IsTest φ) :
    (∫ x, ⟪matrixField u x (grad (partials u l) x), grad φ x⟫_ℝ ∂D.measure) =
    (∫ x, ⟪forcing u l x, grad φ x⟫_ℝ ∂D.measure) := by
  have hc (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have h := residual_free hw l hl hc φ (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
  have ha : ContinuousOn (fun x => matrixField u x (grad (partials u l) x)) D.domain := by
    intro x hx
    have hg := partials_regular l 1 (u := u) (x := x) (by rw [Nat.add_comm]; exact hc x hx)
    have hd := grad_cont (u := partials u l) (x := x) (by simpa using hg)
    have hm := (flux_smooth.continuous_fderiv (by simp)).continuousAt.comp
      (grad_cont (u := u) (x := x) ((hc x hx).of_le (by simp)))
    exact (hm.clm_apply hd).continuousWithinAt
  have hf : ContinuousOn (forcing u l) D.domain := fun x hx =>
    (forcing_regular l 0 (u := u) (x := x)
      ((hc x hx).of_le (Nat.cast_le.mpr (by omega)))).continuousAt.continuousWithinAt
  simp only [residual, inner_sub_left] at h
  rw [integral_sub (grad_int ha hφ) (grad_int hf hφ), sub_eq_zero] at h
  unfold Disk.measure euclideanVolume
  rw [test_restrict (fun x => matrixField u x (grad (partials u l) x)) hφ.2.2, test_restrict (forcing u l) hφ.2.2]
  exact h

lemma localHolder_scalar {D : Disk m} {β : ℝ≥0} {v : E m → E 1} {w : E m → ℝ}
    (hv : D.LocalHolder 1 β v) (hw : ContinuousOn w D.domain)
    (he : (fun x => v x 0) =ᵐ[D.measure] w) : D.LocalHolder 1 β w := by
  let p : E 1 →L[ℝ] ℝ := PiLp.proj 2 _ 0
  have ho : IsOpen D.domain := Metric.isOpen_ball
  have eq : EqOn w (p ∘ v) D.domain :=
    Measure.eqOn_of_ae_eq (μ := volume) he.symm hw
      (p.continuous.comp_continuousOn hv.1.continuousOn)
      (by rw [ho.interior_eq]; exact subset_closure)
  refine ⟨(p.contDiff.comp_contDiffOn hv.1).congr eq, ?_⟩
  intro B hB
  obtain ⟨C,hC⟩ := hv.2 B hB
  let L := ContinuousLinearMap.compL ℝ (E m) (E 1) ℝ p
  let a := (continuousMultilinearCurryFin1 ℝ (E m) ℝ).symm
  let b := continuousMultilinearCurryFin1 ℝ (E m) (E 1)
  have e (x) (hx : x ∈ B.domain) :
      iteratedFDeriv ℝ 1 w x = a (L (b (iteratedFDeriv ℝ 1 v x))) := by
    have hx' := ho.mem_nhds (hB (subset_closure hx))
    have hh : w =ᶠ[𝓝 x] p ∘ v := eventually_of_mem hx' fun _ hy => eq hy
    ext1 z
    rw [iteratedFDeriv_one_apply, hh.fderiv_eq,
      fderiv_comp x p.differentiableAt ((hv.1.contDiffAt hx').differentiableAt (by simp)),
      p.fderiv]
    change p (fderiv ℝ v x (z 0)) = p (iteratedFDeriv ℝ 1 v x (fun _ => z 0))
    rw [iteratedFDeriv_one_apply]
  refine ⟨‖L‖₊ * C,?_⟩
  intro x hx y hy
  rw [e x hx, e y hy, a.isometry.edist_eq, ENNReal.coe_mul, mul_assoc]
  refine (L.lipschitzWith _ _).trans ?_
  rw [b.isometry.edist_eq]
  exact mul_le_mul_right (hC x hx y hy) _

theorem graph_linear_gain {B : Disk m} {u w : E m → ℝ} {F : E m → E m}
    {ρ β : ℝ≥0} (hβ : 0 < β) (hlt : β < ρ) (hr : ρ < 1)
    (hu : ∀ x ∈ closure B.domain, ContDiffAt ℝ 1 u x)
    (hw : ContinuousOn w B.domain)
    {K L : ℝ≥0} (hA : HolderOnWith K ρ (matrixField u) B.domain)
    (hF : HolderOnWith L ρ F B.domain)
    {v : B.Pair 1} (hv : (fun x => v.fst x 0) =ᵐ[B.measure] w)
    (hs : B.SolvesDiv (matrixField u) F v) :
    B.LocalHolder 1 β w := by
  obtain ⟨M,hM⟩ := (disk_compact B).exists_bound_of_continuousOn
    (f := grad u) (fun x hx => (grad_cont (hu x hx)).continuousWithinAt)
  let a := (Real.sqrt (1 + M ^ 2) ^ 3)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hq (x) (hx : x ∈ B.domain) := (ellipticity (grad u x)).2.2.2.2.2 M
    (hM x (subset_closure hx))
  have H := linearHolder B (matrixField u) F v a 1 (max (K : ℝ) L) ρ ha
    zero_lt_one (by positivity) (by exact_mod_cast hβ.trans hlt) (by exact_mod_cast hr)
    (fun x _ r s => ((ellipticity (grad u x)).2.2.2.2.1 r s).trans (real_inner_comm _ _))
    (fun x hx r => (hq x hx r).1)
    (fun x hx r => by rw [one_mul]; exact (hq x hx r).2)
    (fun x hx y hy => by
      rw [← dist_eq_norm]
      exact (hA.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun x hx y hy => by
      rw [← dist_eq_norm]
      exact (hF.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hs
  obtain ⟨g,hg,_,hreg⟩ := H
  apply localHolder_scalar (hreg β hβ (by exact_mod_cast hlt)) hw
  filter_upwards [hg,hv] with x hx ex
  exact (congrArg (fun z : E 1 => z 0) hx).trans ex



def difference {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E m → F) (e : E m) (h : ℝ) (x : E m) :=
  h⁻¹ • (f (x+h • e) - f x)

def sourceQuotient (A : E m → E m →L[ℝ] E m) (F : E m → E m) (w : E m → ℝ)
    (e : E m) (h : ℝ) (x : E m) :=
  difference F e h x - difference A e h x (grad w x)

lemma linear_quotient {D : Disk m} {A : E m → E m →L[ℝ] E m} {F : E m → E m}
    {w : E m → ℝ} (hA : ContinuousOn A D.domain) (hF : ContinuousOn F D.domain)
    (hw : ∀ x ∈ D.domain, ContDiffAt ℝ 1 w x)
    (hd : DivFree D (fun x => A x (grad w x) - F x))
    {φ : E m → ℝ} (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D.domain) (e : E m) (h : ℝ)
    (ha : ∀ x ∈ tsupport φ, x+h • e ∈ D.domain) {S : Set (E m)} (hS : tsupport φ ⊆ S) :
    (∫ x in S, ⟪A (x+h • e) (grad (quotient w e h) x) - sourceQuotient A F w e h x,
      grad φ x⟫_ℝ) = 0 := by
  let G := fun x => A x (grad w x) - F x
  have hg : ContinuousOn G D.domain :=
    (hA.clm_apply (fun x hx => (grad_cont (hw x hx)).continuousWithinAt)).sub hF
  have hi (a : E m) (ht : ∀ x ∈ tsupport φ, x+a ∈ D.domain) :
      IntegrableOn (fun x => ⟪G (x+a), grad φ x⟫_ℝ) (tsupport φ) :=
    ContinuousOn.integrableOn_compact hk
      ((hg.comp (f := fun y => y+a) (by fun_prop) ht).inner
        (fun _ _ => (grad_cont hc.contDiffAt).continuousWithinAt))
  have hz : ∀ x ∈ tsupport φ, x+(0:E m) ∈ D.domain := fun _ hx => by simpa using hs hx
  have hi0 := hi 0 hz
  have he0 := hd.shift hc hk 0 hz
  simp only [add_zero] at hi0 he0
  let Q := fun x => A (x+h • e) (grad (quotient w e h) x) - sourceQuotient A F w e h x
  rw [test_restrict Q hS, ← test_restrict Q (Subset.rfl (s := tsupport φ))]
  calc
    _ = ∫ x in tsupport φ, h⁻¹ * (⟪G (x+h • e),grad φ x⟫_ℝ - ⟪G x,grad φ x⟫_ℝ) := by
      apply setIntegral_congr_fun (isClosed_tsupport φ).measurableSet
      intro x hx
      dsimp only
      rw [← inner_sub_left, ← real_inner_smul_left]
      congr 1
      dsimp only [Q,sourceQuotient,difference,G]
      rw [grad_quotient ((hw _ (hs hx)).differentiableAt one_ne_zero)
        ((hw _ (ha x hx)).differentiableAt one_ne_zero)]
      simp only [map_smul, map_sub, ContinuousLinearMap.smul_apply, sub_apply, smul_sub]
      abel
    _ = 0 := by
      rw [integral_const_mul, integral_sub (hi _ ha) hi0, hd.shift hc hk _ ha, he0]
      simp

lemma forced_cutoff (p v w f : E m) (z : ℝ) {L : ℝ} (hp : ‖p‖ ≤ L) :
    let c := (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 4
    c * (z ^ 2 * ‖v‖ ^ 2) ≤
      ⟪fderiv ℝ flux p v - f, z ^ 2 • v + (2*z) • w⟫_ℝ +
      3 * ‖w‖ ^ 2 + (1 + (4*c)⁻¹) * ‖z • f‖ ^ 2 := by
  intro c
  have hc : 0 < c := by unfold c; positivity
  have ha := avg_cutoff_bound p p v w z hp hp
  rw [avg_diag] at ha
  have hb : z^2 * ⟪f,v⟫_ℝ ≤ c * (z^2 * ‖v‖^2) + (4*c)⁻¹ * ‖z • f‖^2 := by
    have h := sq_nonneg ‖z • f - (2*c) • (z • v)‖
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      norm_smul (2*c), norm_smul z v, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h
    apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
    field_simp
    nlinarith
  have hd := sq_nonneg ‖z • f - w‖
  rw [norm_sub_sq_real, real_inner_smul_left] at hd
  have he : (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 2 = 2*c := by unfold c; ring
  rw [he] at ha
  rw [inner_sub_left, inner_add_right f, real_inner_smul_right, real_inner_smul_right]
  linarith only [ha,hb,hd]


lemma difference_uniform {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E m → F} {K : Set (E m)} (hk : IsCompact K)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 G x) (e : E m) (he : ‖e‖ = 1) :
    TendstoUniformlyOn (difference G e) (fun x => fderiv ℝ G x e) (𝓝[≠] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have H : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, t ≠ 0 →
      dist (fderiv ℝ G y e) (difference G e t y) < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    let L := fderiv ℝ G x
    have near : Tendsto (fun r : ℝ × E m => (r.2+r.1 • e,r.2)) (𝓝 (0,x)) (𝓝 (x,x)) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun r : ℝ × E m => (r.2+r.1 • e,r.2)) (0,x) by fun_prop)
    have small := near.eventually
      (((hc x hx).hasStrictFDerivAt one_ne_zero).isLittleO.def (half_pos hε))
    have cont : ContinuousAt (fun r : ℝ × E m => fderiv ℝ G r.2 e) (0,x) :=
      (((hc x hx).continuousAt_fderiv one_ne_zero).comp continuousAt_snd).clm_apply continuousAt_const
    filter_upwards [small, cont.eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with r hr hr' hn
    refine (dist_triangle_right _ _ (L e)).trans_lt ?_
    rw [← add_halves ε]
    refine add_lt_add_of_lt_of_le hr' ?_
    rw [add_sub_cancel_left, map_smul, norm_smul, he, mul_one] at hr
    rw [dist_eq_norm, difference, ← inv_smul_smul₀ hn (L e), ← smul_sub, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hn), mul_comm]
    exact hr
  filter_upwards [H.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hn
  exact fun _ hx => ht _ hx hn

lemma source_uniform {A : E m → E m →L[ℝ] E m} {F : E m → E m} {w : E m → ℝ}
    {K : Set (E m)} (hk : IsCompact K)
    (hA : ∀ x ∈ K, ContDiffAt ℝ 1 A x)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) (i : Fin m) :
    TendstoUniformlyOn (sourceQuotient A F w (EuclideanSpace.single i 1))
      (fun x => partialD F i x - partialD A i x (grad w x)) (𝓝[≠] 0) K := by
  let e : E m := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := grad w)
    (fun x hx => (grad_cont (hw x hx)).continuousWithinAt)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (|M|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (difference_uniform hk hA e he) δ hd,
    Metric.tendstoUniformlyOn_iff.mp (difference_uniform hk hF e he) δ hd] with h ha hf
  intro x hx
  have ha' : ‖partialD A i x - difference A e h x‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (ha x hx).le
  have hb : dist (partialD A i x (grad w x)) (difference A e h x (grad w x)) ≤ δ * |M| := by
    rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
    exact ((partialD A i x - difference A e h x).le_opNorm _).trans
      (mul_le_mul ha' ((hM x hx).trans (le_abs_self M)) (norm_nonneg _) hd.le)
  have eq : δ + δ * |M| = ε := by
    rw [← mul_one_add, add_comm, div_mul_cancel₀ _ (by positivity : |M|+1 ≠ 0)]
  exact (dist_sub_sub_le _ _ _ _).trans_lt ((add_lt_add_of_lt_of_le (hf x hx) hb).trans_eq eq)


lemma forced_energy {B : Disk m} {z v : E m → ℝ} {p f : E m → E m}
    (hc : ContDiff ℝ 1 z) (hk : HasCompactSupport z)
    (hs : B.domain ⊆ tsupport z) (hz : ∀ x ∈ B.domain, z x = 1)
    (hv : ∀ x ∈ tsupport z, ContDiffAt ℝ 1 v x)
    (hp : ContinuousOn p (tsupport z)) (hf : ContinuousOn f (tsupport z))
    {L M N : ℝ} (hl : ∀ x ∈ tsupport z, ‖p x‖ ≤ L)
    (hm : ∀ x ∈ tsupport z, ‖v x‖ ≤ M) (hn : ∀ x ∈ tsupport z, ‖f x‖ ≤ N)
    (hd : ∀ φ : E m → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ tsupport z →
      (∫ x in tsupport z, ⟪fderiv ℝ flux (p x) (grad v x) - f x, grad φ x⟫_ℝ) = 0) :
    let c := (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 4
    (∫ x in B.domain, ‖v x‖ ^ 2) + (∫ x in B.domain, ‖grad v x‖ ^ 2) ≤
      (∫ _ in B.domain, M ^ 2) + (∫ x in tsupport z,
        3 * (M ^ 2 * ‖grad z x‖ ^ 2) + (1 + (4*c)⁻¹) * (‖z x‖ ^ 2 * N ^ 2)) / c := by
  intro c
  have cp : 0 < c := by unfold c; positivity
  have hK : IsCompact (tsupport z) := hk
  have hv' : ContinuousOn v (tsupport z) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (grad v) (tsupport z) := fun x hx => (grad_cont (hv x hx)).continuousWithinAt
  have hgz : Continuous (grad z) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  apply add_le_add
  · have : IsFiniteMeasure (volume.restrict B.domain) := disk_finite B
    apply setIntegral_mono_on ((ContinuousOn.integrableOn_compact hK
      (hv'.norm.pow 2)).mono_set hs) (integrable_const _) Metric.isOpen_ball.measurableSet
    exact fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hm x (hs hx)) 2
  let φ := fun x => z x ^ 2 * v x
  have ht : tsupport φ ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport z)
    intro x hx
    exact subset_tsupport z (fun he => hx (by simp [φ,he]))
  have hφ : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport z
    · exact (hc.contDiffAt.pow 2).mul (hv x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx))
  let T := fun x => ⟪fderiv ℝ flux (p x) (grad v x) - f x, grad φ x⟫_ℝ
  let R := fun x => 3 * (M ^ 2 * ‖grad z x‖ ^ 2) + (1 + (4*c)⁻¹) * (‖z x‖ ^ 2 * N ^ 2)
  let J := fun x => z x ^ 2 * ‖grad v x‖ ^ 2
  have iT : IntegrableOn T (tsupport z) := by
    apply ContinuousOn.integrableOn_compact hK
    have ha := (flux_smooth.continuous_fderiv (by simp)).comp_continuousOn hp
    exact ((ha.clm_apply hg).sub hf).inner fun _ _ => (grad_cont hφ.contDiffAt).continuousWithinAt
  have iR : IntegrableOn R (tsupport z) :=
    ContinuousOn.integrableOn_compact hK (by unfold R; have := hc.continuous; fun_prop)
  have iJ : IntegrableOn J (tsupport z) :=
    ContinuousOn.integrableOn_compact hK ((hc.continuous.continuousOn.pow 2).mul (hg.norm.pow 2))
  have hi : (∫ x in tsupport z, c * J x) ≤ ∫ x in tsupport z, T x + R x := by
    apply setIntegral_mono_on (iJ.const_mul c) (iT.add iR) hK.measurableSet
    intro x hx
    dsimp only [Pi.add_apply,T,R,J,φ]
    rw [cutoff_grad (hc.differentiable one_ne_zero x) ((hv x hx).differentiableAt one_ne_zero),
      ← add_assoc]
    refine (forced_cutoff _ _ (v x • grad z x) (f x) _ (hl x hx)).trans ?_
    rw [norm_smul, norm_smul, mul_pow, mul_pow]
    change _ + (1 + (4*c)⁻¹) * _ ≤ _
    gcongr
    · exact hm x hx
    · exact hn x hx
  rw [integral_const_mul, integral_add iT iR, show (∫ x in tsupport z, T x) = 0 from hd φ hφ ht,
    zero_add] at hi
  apply (le_div_iff₀' cp).mpr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ cp.le) hi
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set iJ
    (Eventually.of_forall (fun x => by unfold J; positivity)) (Eventually.of_forall hs))
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  exact fun x hx => by simp [J,hz x hx]


lemma uniform_bound {F : Type} [NormedAddCommGroup F] {K : Set (E m)}
    {f : ℝ → E m → F} {g : E m → F}
    (hk : IsCompact K) (hg : ContinuousOn g K) (ht : TendstoUniformlyOn f g (𝓝[≠] 0) K) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ x ∈ K, ‖f h x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg
  refine ⟨C+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with h hh x hx
  simpa using (dist_triangle 0 (g x) (f h x)).trans
    (add_le_add (by simpa using hC x hx : dist 0 (g x) ≤ C) (hh x hx).le)

set_option maxHeartbeats 600000 in
lemma forced_bounded {D B : Disk m} {u w : E m → ℝ} {F : E m → E m}
    (hB : closure B.domain ⊆ D.domain)
    (hu : ∀ x ∈ D.domain, ContDiffAt ℝ 2 u x)
    (hw : ∀ x ∈ D.domain, ContDiffAt ℝ 1 w x)
    (hf : ∀ x ∈ D.domain, ContDiffAt ℝ 1 F x)
    (hd : DivFree D (fun x => matrixField u x (grad w x) - F x)) (i : Fin m) :
    let e : E m := EuclideanSpace.single i 1
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0,
      (∀ x ∈ closure B.domain, x+h • e ∈ D.domain) ∧
      ∃ v : B.Pair 1, v ∈ B.W12 1 ∧ ‖v‖ ≤ C ∧
        v.fst =ᵐ[B.measure] (fun x => WithLp.toLp 2 (fun _ => quotient w e h x)) ∧
        v.snd =ᵐ[B.measure] (fun x => scalarRow (grad (quotient w e h) x)) := by
  intro e
  have he : ‖e‖ = 1 := by simp [e]
  have ho : IsOpen D.domain := Metric.isOpen_ball
  obtain ⟨z,hc,hk,hs,hsub,hz⟩ := cutoff_exists (disk_compact B) ho hB
  have hK : IsCompact (tsupport z) := hk
  have hg (x) (hx : x ∈ D.domain) := grad_cont ((hu x hx).of_le (by norm_num))
  have ha (x) (hx : x ∈ D.domain) : ContDiffAt ℝ 1 (matrixField u) x :=
    matrix_regular (n := 1) (by norm_num; exact hu x hx)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (f := grad u)
    (fun x hx => (hg x (hs hx)).continuousWithinAt)
  have shift : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ tsupport z,
      x+h • e ∈ D.domain ∧ ‖grad u (x+h • e)‖ ≤ L+1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have ht : Tendsto (fun r : ℝ × E m => r.2+r.1 • e) (𝓝 (0,x)) (𝓝 x) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun r : ℝ × E m => r.2+r.1 • e) (0,x) by fun_prop)
    exact ht.eventually ((ho.eventually_mem (hs hx)).and
      (((hg x (hs hx)).norm.eventually (gt_mem_nhds
        (show ‖grad u x‖ < L+1 by linarith [hL x hx]))).mono fun _ h => h.le))
  obtain ⟨M,hM⟩ := uniform_bound hK (fun x hx =>
    (((hw x (hs hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt)
    (quotient_uniform hK (fun x hx => hw x (hs hx)) e he)
  have hQ := source_uniform hK (fun x hx => ha x (hs hx))
    (fun x hx => hf x (hs hx)) (fun x hx => hw x (hs hx)) i
  obtain ⟨N,hN⟩ := uniform_bound hK (fun x hx =>
    ((((hf x (hs hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).sub
      ((((ha x (hs hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
        (grad_cont (hw x (hs hx))))).continuousWithinAt) hQ
  let c := (Real.sqrt (1 + (L+1) ^ 2) ^ 3)⁻¹ / 4
  refine ⟨Real.sqrt ((∫ _ in B.domain, M ^ 2) + (∫ x in tsupport z,
    3 * (M ^ 2 * ‖grad z x‖ ^ 2) + (1 + (4*c)⁻¹) * (‖z x‖ ^ 2 * N ^ 2)) / c), ?_⟩
  filter_upwards [shift.filter_mono nhdsWithin_le_nhds,hM,hN] with h hh hm hn
  have hv (x) (hx : x ∈ tsupport z) : ContDiffAt ℝ 1 (quotient w e h) x := by
    have ht : ContDiffAt ℝ 1 (fun y => w (y + h • e)) x :=
      (hw _ (hh x hx).1).comp x (contDiffAt_id.add contDiffAt_const)
    exact contDiffAt_const.mul (ht.sub (hw _ (hs hx)))
  obtain ⟨v,hv',hv1,hv2⟩ := scalar_pair (B := B) (fun x hx => hv x (hsub hx))
  refine ⟨fun x hx => (hh x (hsub hx)).1,v,hv',?_,hv1,hv2⟩
  apply Real.le_sqrt_of_sq_le
  rw [pair_energy hv1 hv2]
  have hA : ContinuousOn (matrixField u) D.domain :=
    fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have hF : ContinuousOn F D.domain := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have ht : MapsTo (fun y => y+h • e) (tsupport z) D.domain := fun x hx => (hh x hx).1
  have ht' : ContinuousOn (fun y => y+h • e) (tsupport z) := by fun_prop
  apply forced_energy hc hk (subset_closure.trans hsub) (fun x hx => hz x (subset_closure hx))
    hv (p := fun x => grad u (x+h • e)) (f := sourceQuotient (matrixField u) F w e h)
    _ _ (fun x hx => (hh x hx).2) hm hn
  · intro φ hφ htφ
    exact linear_quotient hA hF hw hd hφ (hk.of_isClosed_subset (isClosed_tsupport _) htφ)
      (htφ.trans hs) e h (fun x hx => (hh x (htφ hx)).1) htφ
  · exact (show ContinuousOn (grad u) D.domain from
      fun x hx => (hg x hx).continuousWithinAt).comp ht' ht
  · exact ((continuousOn_const (c := h⁻¹)).smul ((hF.comp ht' ht).sub (hF.mono hs))).sub
      (((continuousOn_const (c := h⁻¹)).smul ((hA.comp ht' ht).sub (hA.mono hs))).clm_apply
        fun x hx => (grad_cont (hw _ (hs hx))).continuousWithinAt)


theorem differentiated_bounded {D B : Disk m} {u : E m → ℝ}
    (hw : WeakEquation D u) (l : List (Fin m)) (hl : 1 ≤ l.length)
    (hu : ContDiffOn ℝ (↑(l.length+1)) u D.domain)
    (i : Fin m) (hB : closure B.domain ⊆ D.domain) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∃ v : B.Pair 1, v ∈ B.W12 1 ∧ ‖v‖ ≤ C ∧
      (fun x => v.fst x 0) =ᵐ[B.measure] quotient (partials u l) (EuclideanSpace.single i 1) h := by
  have hc (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have h1 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ (↑(1+l.length)) u x := by
    rw [Nat.add_comm]
    exact hc x hx
  have h2 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ 2 u x := by
    simpa using (hc x hx).of_le (Nat.cast_le.mpr (show 2 ≤ l.length+1 by omega))
  obtain ⟨C,hC⟩ := forced_bounded hB h2
    (w := partials u l) (F := forcing u l)
    (fun x hx => partials_regular l 1 (h1 x hx))
    (fun x hx => forcing_regular l 1 (h1 x hx)) (residual_free hw l hl hc) i
  refine ⟨C,?_⟩
  filter_upwards [hC] with h hh
  obtain ⟨_,v,hv,hb,he,_⟩ := hh
  refine ⟨v,hv,hb,?_⟩
  filter_upwards [he] with x hx
  exact congrArg (fun y : E 1 => y 0) hx


lemma compact_L2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Disk m} {g : ℕ → E m → H} {f : E m → H}
    (hg : ∀ n, ContinuousOn (g n) (closure B.domain))
    (hf : ContinuousOn f (closure B.domain))
    (ht : TendstoUniformlyOn g f atTop (closure B.domain)) :
    ∃ (v : ℕ → Lp H 2 B.measure) (u : Lp H 2 B.measure),
      (∀ n, v n =ᵐ[B.measure] g n) ∧ u =ᵐ[B.measure] f ∧ Tendsto v atTop (𝓝 u) := by
  let v := fun n => (disk_memLp (B := B) (hg n)).toLp (g n)
  let u := (disk_memLp (B := B) hf).toLp f
  have hv (n) : v n =ᵐ[B.measure] g n := (disk_memLp (hg n)).coeFn_toLp
  have hu : u =ᵐ[B.measure] f := (disk_memLp hf).coeFn_toLp
  refine ⟨v,u,hv,hu,strong_of_uniform ?_⟩
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with n hn
  filter_upwards [hv n,hu,ae_restrict_mem (μ := euclideanVolume m)
    (show MeasurableSet B.domain from Metric.isOpen_ball.measurableSet)] with x hx hy hB
  rw [hx,hy,← dist_eq_norm,dist_comm]
  exact (hn x (subset_closure hB)).le

lemma pairing_limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : ℕ → H} {a b : H} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : ∀ n, ‖v n‖ ≤ C)
    (hw : ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (v n)) atTop (𝓝 (f b))) :
    Tendsto (fun n => ⟪u n, v n⟫_ℝ) atTop (𝓝 ⟪a,b⟫_ℝ) := by
  have hz : Tendsto (fun n => ⟪u n - a, v n⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const C
    rw [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => norm_nonneg _) fun n => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))
  simpa [inner_sub_left] using hz.add (hw (innerSL ℝ a))

lemma integral_pair_limit {B : Disk m} {f : ℕ → E m → E m} {g t : E m → E m}
    (hf : ∀ n, ContinuousOn (f n) (closure B.domain))
    (hg : ContinuousOn g (closure B.domain)) (ht : ContinuousOn t (closure B.domain))
    (hc : TendstoUniformlyOn f g atTop (closure B.domain)) :
    Tendsto (fun n => ∫ x, ⟪f n x,t x⟫_ℝ ∂B.measure) atTop
      (𝓝 (∫ x, ⟪g x,t x⟫_ℝ ∂B.measure)) := by
  obtain ⟨v,u,hv,hu,hl⟩ := compact_L2 hf hg hc
  let w := (disk_memLp ht).toLp t
  have he (z : Lp (E m) 2 B.measure) (a : E m → E m) (hz : z =ᵐ[B.measure] a) :
      ⟪z,w⟫_ℝ = ∫ x, ⟪a x,t x⟫_ℝ ∂B.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz,(disk_memLp ht).coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  simp_rw [← he u g hu, ← fun n => he (v n) (f n) (hv n)]
  exact hl.inner tendsto_const_nhds


set_option maxHeartbeats 600000 in
lemma shifted_pair_limit {B : Disk m} {A : E m → E m →L[ℝ] E m}
    {e : E m} {s : ℕ → ℝ} {v : ℕ → B.Pair 1} {w : B.Pair 1} {C : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (ha : ∀ x ∈ closure B.domain, ContinuousAt A x)
    (ha' : ∀ n x, x ∈ closure B.domain → ContinuousAt A (x+s n • e))
    (sym : ∀ x a b, ⟪A x a,b⟫_ℝ = ⟪a,A x b⟫_ℝ)
    (hv : ∀ n, ‖v n‖ ≤ C)
    (hw : ∀ f : Lp (Jacobian m 1) 2 B.measure →L[ℝ] ℝ,
      Tendsto (fun n => f (v n).snd) atTop (𝓝 (f w.snd)))
    {t : E m → E m} (ht : Continuous t) :
    Tendsto (fun n => ∫ x, ⟪A (x+s n • e) (WithLp.toLp 2 (fun i => (v n).snd x i 0)), t x⟫_ℝ
      ∂B.measure) atTop
      (𝓝 (∫ x, ⟪A x (WithLp.toLp 2 (fun i => w.snd x i 0)), t x⟫_ℝ ∂B.measure)) := by
  let T := fun (h : ℝ) x => scalarRow (A (x+h • e) (t x))
  have hr : Continuous (scalarRow (m := m)) := by unfold scalarRow; fun_prop
  have hc (h : ℝ) (x : E m) (hx : ContinuousAt A (x+h • e)) : ContinuousAt (T h) x :=
    hr.continuousAt.comp ((hx.comp (f := fun y => y+h • e) (by fun_prop)).clm_apply ht.continuousAt)
  have h0 (x) (hx : x ∈ closure B.domain) := hc 0 x (by simpa using ha x hx)
  have hu : TendstoUniformlyOn T (T 0) (𝓝 0) (closure B.domain) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply (disk_compact B).eventually_forall_of_forall_eventually
    intro x hx
    have H : ContinuousAt (fun z : ℝ × E m => T z.1 z.2) (0,x) :=
      hr.continuousAt.comp (((show ContinuousAt A (x+(0:ℝ) • e) by simpa using ha x hx).comp
        (f := fun z : ℝ × E m => z.2+z.1 • e) (by fun_prop)).clm_apply
          (ht.continuousAt.comp continuousAt_snd))
    have H0 : ContinuousAt (fun z : ℝ × E m => T 0 z.2) (0,x) := (h0 x hx).tendsto.comp (show Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) from continuousAt_snd)
    exact (H0.dist H).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨z,y,hz,hy,hl⟩ := compact_L2 (B := B)
    (fun n x hx => (hc (s n) x (ha' n x hx)).continuousWithinAt)
    (fun x hx => (h0 x hx).continuousWithinAt) (hu.seq_tendstoUniformlyOn _ hs)
  have he (r : ℝ) (a : Lp (Jacobian m 1) 2 B.measure) (b : B.Pair 1)
      (heq : a =ᵐ[B.measure] T r) :
      ⟪a,b.snd⟫_ℝ =
        ∫ x, ⟪A (x+r • e) (WithLp.toLp 2 (fun i => b.snd x i 0)), t x⟫_ℝ ∂B.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
    unfold T
    rw [row_inner, real_inner_comm, ← sym]
  have h := pairing_limit (v := fun n => (v n).snd) hl
    (fun n => (WithLp.norm_snd_le _ _).trans (hv n)) hw
  simp_rw [he 0 y w hy, zero_smul, add_zero, fun n => he (s n) (z n) (v n) (hz n)] at h
  exact h


set_option maxHeartbeats 800000 in
theorem forced_limit {D B : Disk m} {u w : E m → ℝ} {F : E m → E m}
    (hB : closure B.domain ⊆ D.domain)
    (hu : ∀ x ∈ D.domain, ContDiffAt ℝ 2 u x)
    (hw : ∀ x ∈ D.domain, ContDiffAt ℝ 1 w x)
    (hf : ∀ x ∈ D.domain, ContDiffAt ℝ 1 F x)
    (hd : DivFree D (fun x => matrixField u x (grad w x) - F x)) (i : Fin m) :
    ∃ v : B.Pair 1, (fun x => v.fst x 0) =ᵐ[B.measure] partialD w i ∧
      B.SolvesDiv (matrixField u)
        (fun x => partialD F i x - partialD (matrixField u) i x (grad w x)) v := by
  let e : E m := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  let A := matrixField u
  have ha (x) (hx : x ∈ D.domain) : ContDiffAt ℝ 1 A x :=
    matrix_regular (n := 1) (by norm_num; exact hu x hx)
  have hA : ContinuousOn A D.domain := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have hF : ContinuousOn F D.domain := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := forced_bounded hB hu hw hf hd i
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually hC)
  let r := fun n : ℕ => s (n+N)
  have hr : Tendsto r atTop (𝓝[≠] 0) := hs.comp (tendsto_add_atTop_nat N)
  have shift (n : ℕ) := (hN (n+N) (Nat.le_add_left N n)).1
  choose b hb hn hb1 hb2 using fun n : ℕ => (hN (n+N) (Nat.le_add_left N n)).2
  obtain ⟨v,σ,hv,_,hσ,hv1,hv2,_⟩ := Disk.compactness B (B.W12 1) (.inl rfl) b C hb hn
  let t := r ∘ σ
  have ht : Tendsto t atTop (𝓝[≠] 0) := hr.comp hσ.tendsto_atTop
  have hw' := fun x hx => hw x (hB hx)
  refine ⟨v,?_,hv,?_⟩
  · exact value_limit (w := b ∘ σ) (q := fun n => quotient w e (t n))
      (f := fun x => fderiv ℝ w x e)
      (fun x hx => (((hw' x hx).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt) (fun n => hb1 (σ n))
      ((quotient_uniform (disk_compact B) hw' e he).seq_tendstoUniformlyOn _ ht) hv1
  intro φ hφ
  have hc : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hg : Continuous (grad φ) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  have hshift (n) : MapsTo (fun x => x+t n • e) (closure B.domain) D.domain :=
    fun x hx => shift (σ n) x hx
  have hl := shifted_pair_limit (A := A) (e := e) (v := b ∘ σ) (w := v)
    (ht.mono_right nhdsWithin_le_nhds) (fun x hx => (ha x (hB hx)).continuousAt)
    (fun n x hx => (ha _ (hshift n hx)).continuousAt)
    (fun x => (ellipticity (grad u x)).2.2.2.2.1) (fun n => hn (σ n)) hv2 hg
  let Q := fun n => sourceQuotient A F w e (t n)
  have hQ (n) : ContinuousOn (Q n) (closure B.domain) := by
    have ht' : ContinuousOn (fun x => x+t n • e) (closure B.domain) := by fun_prop
    exact ((continuousOn_const (c := (t n)⁻¹)).smul
      ((hF.comp ht' (hshift n)).sub (hF.mono hB))).sub
      (((continuousOn_const (c := (t n)⁻¹)).smul
        ((hA.comp ht' (hshift n)).sub (hA.mono hB))).clm_apply
        fun x hx => (grad_cont (hw' _ hx)).continuousWithinAt)
  have hq := (source_uniform (disk_compact B) (fun x hx => ha x (hB hx))
    (fun x hx => hf x (hB hx)) hw' i).seq_tendstoUniformlyOn _ ht
  have hq' := integral_pair_limit hQ (fun x hx =>
    ((((hf x (hB hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).sub
      ((((ha x (hB hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
        (grad_cont (hw' x hx)))).continuousWithinAt) hg.continuousOn hq
  refine tendsto_nhds_unique hl (hq'.congr' (Eventually.of_forall ?_))
  intro n
  let q := quotient w e (t n)
  have heq := linear_quotient hA hF hw hd hc hφ.2.1
    (hφ.2.2.trans (subset_closure.trans hB)) e (t n)
    (fun x hx => hshift n (subset_closure (hφ.2.2 hx))) hφ.2.2
  have hvq : ContinuousOn (grad q) (closure B.domain) := by
    intro x hx
    have h1 : ContDiffAt ℝ 1 (fun y => w (y + t n • e)) x :=
      (hw _ (hshift n hx)).comp x (contDiffAt_id.add contDiffAt_const)
    exact (grad_cont (u := q) (contDiffAt_const.mul (h1.sub (hw' x hx)))).continuousWithinAt
  have hi : IntegrableOn (fun x => ⟪A (x+t n • e) (grad q x),grad φ x⟫_ℝ) B.domain :=
    (ContinuousOn.integrableOn_compact (disk_compact B)
      (((hA.comp (f := fun x => x+t n • e) (by fun_prop) (hshift n)).clm_apply hvq).inner
        hg.continuousOn)).mono_set subset_closure
  have hj : IntegrableOn (fun x => ⟪Q n x,grad φ x⟫_ℝ) B.domain :=
    (ContinuousOn.integrableOn_compact (disk_compact B)
      ((hQ n).inner hg.continuousOn)).mono_set subset_closure
  simp only [inner_sub_left] at heq
  rw [integral_sub hi hj,sub_eq_zero] at heq
  refine heq.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hb2 (σ n)] with x hx
  dsimp only [Function.comp_apply]
  rw [hx]
  rfl


section Holder
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {D : Disk m} {n : ℕ} {ρ : ℝ≥0} {f : E m → X} {g : E m → Y}

lemma lh_succ : D.LocalHolder (n+1) ρ f ↔
    DifferentiableOn ℝ f D.domain ∧ D.LocalHolder n ρ (fderiv ℝ f) := by
  unfold LocalHolder
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen
    (show IsOpen D.domain from Metric.isOpen_ball)]
  simp only [HolderOnWith, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    (continuousMultilinearCurryRightEquiv' ℝ n (E m) X).symm.isometry.edist_eq]
  simp [and_assoc]

lemma lh_zero : D.LocalHolder 0 ρ f ↔ ContinuousOn f D.domain ∧
    ∀ B : Disk m, closure B.domain ⊆ D.domain → ∃ C, HolderOnWith C ρ f B.domain := by
  simp only [LocalHolder, Nat.cast_zero, contDiffOn_zero, HolderOnWith,
    iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    (continuousMultilinearCurryFin0 ℝ (E m) X).symm.isometry.edist_eq]

lemma lh_congr (hf : D.LocalHolder n ρ f) {u : E m → X} (he : EqOn u f D.domain) :
    D.LocalHolder n ρ u := by
  refine ⟨hf.1.congr he,?_⟩
  intro B hB
  obtain ⟨C,hC⟩ := hf.2 B hB
  have hh (x) (hx : x ∈ B.domain) : iteratedFDeriv ℝ n u x = iteratedFDeriv ℝ n f x :=
    ((show u =ᶠ[𝓝 x] f from eventually_of_mem
      ((show IsOpen D.domain from Metric.isOpen_ball).mem_nhds (hB (subset_closure hx)))
      fun _ hy => he hy).iteratedFDeriv ℝ n).eq_of_nhds
  refine ⟨C,fun x hx y hy => ?_⟩
  rw [hh x hx,hh y hy]
  exact hC x hx y hy

lemma lh_prod (hf : D.LocalHolder n ρ f) (hg : D.LocalHolder n ρ g) :
    D.LocalHolder n ρ (fun x => (f x,g x)) := by
  refine ⟨hf.1.prodMk hg.1,?_⟩
  intro B hB
  obtain ⟨C,hC⟩ := hf.2 B hB
  obtain ⟨K,hK⟩ := hg.2 B hB
  have ho (x) (hx : x ∈ B.domain) := (show IsOpen D.domain from Metric.isOpen_ball).mem_nhds
    (hB (subset_closure hx))
  refine ⟨max C K,fun x hx y hy => ?_⟩
  have eq : iteratedFDeriv ℝ n (fun z => (f z,g z)) x -
      iteratedFDeriv ℝ n (fun z => (f z,g z)) y =
      (iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y).prod
        (iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y) := by
    rw [iteratedFDeriv_prodMk (hf.1.contDiffAt (ho x hx)) (hg.1.contDiffAt (ho x hx)) le_rfl,
      iteratedFDeriv_prodMk (hf.1.contDiffAt (ho y hy)) (hg.1.contDiffAt (ho y hy)) le_rfl]
    apply DFunLike.ext; intro; rfl
  rw [edist_dist,dist_eq_norm,eq,ContinuousMultilinearMap.opNorm_prod, ENNReal.ofReal_max]
  apply max_le
  · rw [← dist_eq_norm, ← edist_dist]
    exact (hC x hx y hy).trans (by gcongr; exact le_max_left _ _)
  · rw [← dist_eq_norm, ← edist_dist]
    exact (hK x hx y hy).trans (by gcongr; exact le_max_right _ _)

lemma lh_lower (hr : ρ ≤ 1) (hf : D.LocalHolder (n+1) ρ f) : D.LocalHolder n ρ f := by
  induction n generalizing X with
  | zero =>
    refine lh_zero.mpr ⟨hf.1.continuousOn,?_⟩
    intro B hB
    obtain ⟨C,hC⟩ := (hf.1.mono hB).exists_lipschitzOnWith (by simp)
      (convex_ball _ _).closure (disk_compact B)
    let R : ℝ≥0 := ⟨2*B.radius,by have := B.radius_pos; positivity⟩
    have hb : ∀ x ∈ B.domain, ∀ y ∈ B.domain, edist x y ≤
        ENNReal.ofNNReal R := by
      intro x hx y hy
      rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      change dist x y ≤ 2 * B.radius
      linarith [dist_triangle_right x y B.center, Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
    exact ⟨_,((hC.mono subset_closure).holderOnWith).of_le hb hr⟩
  | succ n ih =>
    obtain ⟨hd,h⟩ := lh_succ.mp hf
    exact lh_succ.mpr ⟨hd,ih h⟩

lemma lh_comp (hr : ρ ≤ 1) (hf : D.LocalHolder n ρ f) {G : X → Y} (hG : ContDiff ℝ ∞ G) :
    D.LocalHolder n ρ (G ∘ f) := by
  induction n generalizing X Y with
  | zero =>
    refine lh_zero.mpr ⟨hG.continuous.comp_continuousOn hf.1.continuousOn,?_⟩
    intro B hB
    obtain ⟨K,hK⟩ := (lh_zero.mp hf).2 B hB
    obtain ⟨C,hC⟩ := ((hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn
      (s := f '' closure B.domain)).exists_lipschitzOnWith_of_compact
        ((disk_compact B).image_of_continuousOn (hf.1.continuousOn.mono hB))
    exact ⟨C*K,by simpa using (hC.holderOnWith.comp hK
      (show MapsTo f B.domain (f '' closure B.domain) from
        fun x hx => mem_image_of_mem f (subset_closure hx)))⟩
  | succ n ih =>
    have hd := lh_succ.mp hf
    refine lh_succ.mpr ⟨(hG.differentiable (by simp)).comp_differentiableOn hd.1,?_⟩
    let H := fun z : X × (E m →L[ℝ] X) => (fderiv ℝ G z.1).comp z.2
    have hH : ContDiff ℝ ∞ H := by
      have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
      exact (hG'.comp contDiff_fst).clm_comp contDiff_snd
    apply lh_congr (ih (lh_prod (lh_lower hr hf) hd.2) hH)
    intro x hx
    exact fderiv_comp x (hG.differentiable (by simp) _)
      (hd.1.differentiableAt (Metric.isOpen_ball.mem_nhds hx))

lemma lh_partial (hr : ρ ≤ 1) (hf : D.LocalHolder (n+1) ρ f) (i : Fin m) :
    D.LocalHolder n ρ (partialD f i) :=
  lh_comp hr (lh_succ.mp hf).2 (G := fun L => L (EuclideanSpace.single i 1))
    (contDiff_id.clm_apply contDiff_const)

variable {u : E m → ℝ}

lemma lh_grad (hr : ρ ≤ 1) (hu : D.LocalHolder (n+1) ρ u) :
    D.LocalHolder n ρ (grad u) := by
  let G := fun L : E m →L[ℝ] ℝ =>
    (WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1)) : E m)
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_piLp 2).mpr fun i => contDiff_id.clm_apply contDiff_const
  exact lh_comp hr (lh_succ.mp hu).2 hG

lemma lh_matrix (hr : ρ ≤ 1) (hu : D.LocalHolder (n+1) ρ u) :
    D.LocalHolder n ρ (matrixField u) :=
  lh_comp hr (lh_grad hr hu) (flux_smooth.fderiv_right (by simp))

lemma lh_partials (hr : ρ ≤ 1) (l : List (Fin m)) (hu : D.LocalHolder (n+l.length) ρ u) :
    D.LocalHolder n ρ (partials u l) := by
  induction l generalizing n with
  | nil => simpa [partials] using hu
  | cons i l ih =>
    rw [partials]
    apply lh_partial hr
    exact ih (by rw [show n+1+l.length = n+(i::l).length by simp; omega]; exact hu)

lemma lh_mono {k : ℕ} (hr : ρ ≤ 1) (hu : D.LocalHolder k ρ f) (h : n ≤ k) :
    D.LocalHolder n ρ f := by
  induction h with
  | refl => exact hu
  | step _ ih => exact ih (lh_lower hr hu)

lemma lh_const (_hr : ρ ≤ 1) (a : X) : D.LocalHolder n ρ (fun _ => a) := by
  induction n generalizing X with
  | zero => exact lh_zero.mpr ⟨continuousOn_const,fun _ _ => ⟨1,HolderWith.const.holderOnWith _⟩⟩
  | succ n ih =>
    refine lh_succ.mpr ⟨differentiableOn_const _,?_⟩
    simpa using! ih (X := E m →L[ℝ] X) 0

lemma lh_forcing (hr : ρ ≤ 1) (l : List (Fin m)) (hu : D.LocalHolder (n+l.length) ρ u) :
    D.LocalHolder n ρ (forcing u l) := by
  induction l generalizing n with
  | nil => rw [forcing]; exact lh_const hr _
  | cons i l ih =>
    cases l with
    | nil => rw [forcing]; exact lh_const hr _
    | cons j l =>
      have h : D.LocalHolder (n+1+(j::l).length) ρ u := by
        rw [show n+1+(j::l).length = n+(i::j::l).length by simp; omega]
        exact hu
      have hF := lh_partial hr (ih h) i
      have hA := lh_partial hr (lh_matrix (n := n+1) hr (lh_mono hr h (by simp))) i
      have hw := lh_grad hr (lh_partials hr (j::l) h)
      let G := fun z : E m × ((E m →L[ℝ] E m) × E m) => z.1 - z.2.1 z.2.2
      have hG : ContDiff ℝ ∞ G :=
        contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))
      rw [forcing]
      exact lh_comp hr (lh_prod hF (lh_prod hA hw)) hG

lemma lh_rebuild (hr : ρ ≤ 1) (hd : DifferentiableOn ℝ f D.domain)
    (hp : ∀ i, D.LocalHolder n ρ (partialD f i)) : D.LocalHolder (n+1) ρ f := by
  let L := fun i : Fin m => ContinuousLinearMap.smulRightL ℝ (E m) X
    (PiLp.proj 2 (fun _ : Fin m => ℝ) i)
  have hsum (s : Finset (Fin m)) :
      D.LocalHolder n ρ (fun x => ∑ i ∈ s, L i (partialD f i x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using lh_const (D := D) (n := n) hr (0 : E m →L[ℝ] X)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact lh_comp hr (lh_prod (lh_comp hr (hp i) (L i).contDiff) ih)
        (G := fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)
  refine lh_succ.mpr ⟨hd,lh_congr (hsum Finset.univ) ?_⟩
  intro x _
  ext1 v
  rw [ContinuousLinearMap.sum_apply]
  change fderiv ℝ f x v = ∑ i, v i • fderiv ℝ f x (EuclideanSpace.single i 1)
  simp_rw [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

end Holder

theorem differentiated : differentiatedSpec := by
  intro m D u l ρ hl hρ hr hu hw
  refine ⟨lh_forcing hr.le l (by rw [Nat.add_comm]; exact hu),
    differentiated_equation hw l hl hu.1,?_⟩
  intro i B hB
  refine ⟨differentiated_bounded hw l hl hu.1 i hB,?_⟩
  have hc (x) (hx : x ∈ D.domain) := hu.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have h1 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ (↑(1+l.length)) u x := by
    rw [Nat.add_comm]
    exact hc x hx
  have h2 (x) (hx : x ∈ D.domain) : ContDiffAt ℝ 2 u x := by
    simpa using (hc x hx).of_le (Nat.cast_le.mpr (show 2 ≤ l.length+1 by omega))
  exact forced_limit hB h2 (w := partials u l) (F := forcing u l)
    (fun x hx => partials_regular l 1 (h1 x hx))
    (fun x hx => forcing_regular l 1 (h1 x hx)) (residual_free hw l hl hc) i

open Metric

lemma larger_disk {D B : Disk m} (hB : closure B.domain ⊆ D.domain) :
    ∃ S : Disk m, closure B.domain ⊆ S.domain ∧ closure S.domain ⊆ D.domain := by
  obtain ⟨r,hr,hs⟩ := (disk_compact B).exists_cthickening_subset_open
    (show IsOpen D.domain from isOpen_ball) hB
  unfold domain at hs
  rw [closure_ball _ B.radius_pos.ne', cthickening_closedBall hr.le B.radius_pos.le] at hs
  refine ⟨⟨B.dim_pos,B.center,r+B.radius,add_pos hr B.radius_pos⟩,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by simpa using hr)),
    closure_ball_subset_closedBall.trans hs⟩


lemma lh_local {D : Disk m} {n : ℕ} {ρ : ℝ≥0} {u : E m → ℝ}
    (h : ∀ B : Disk m, closure B.domain ⊆ D.domain → B.LocalHolder n ρ u) :
    D.LocalHolder n ρ u := by
  constructor
  · intro x hx
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((show IsOpen D.domain from isOpen_ball).mem_nhds hx)
    let B : Disk m := ⟨D.dim_pos,x,r,hr⟩
    have hh := h B (closure_ball_subset_closedBall.trans hs)
    exact (hh.1.contDiffAt (ball_mem_nhds x hr)).contDiffWithinAt
  · intro B hB
    obtain ⟨S,hS,hs⟩ := larger_disk hB
    exact (h S hs).2 B hS

lemma highest_gain {D : Disk m} {u : E m → ℝ} {ρ β : ℝ≥0}
    (l : List (Fin m)) (hl : 1 ≤ l.length) (hr : ρ < 1) (hb : 0 < β) (ht : β < ρ)
    (hu : D.LocalHolder (l.length + 1) ρ u) (hw : WeakEquation D u) (i : Fin m) :
    D.LocalHolder 1 β (partials u (i::l)) := by
  have hA := lh_matrix (n := 1) hr.le (lh_mono hr.le hu (by omega))
  have hw' := lh_partials (n := 1) hr.le l (u := u) (D := D)
    (by rw [Nat.add_comm]; exact hu)
  have hF : D.LocalHolder 0 ρ (forcing u (i::l)) :=
    lh_forcing hr.le _ (by simpa using hu)
  have hc := (lh_partial hr.le hw' i).1.continuousOn
  have he := (differentiated D u l ρ hl (hb.trans ht) hr hu hw).2.2 i
  apply lh_local
  intro B hB
  obtain ⟨v,hv,hs⟩ := (he B hB).2
  obtain ⟨K,hK⟩ := (lh_zero.mp (lh_lower hr.le hA)).2 B hB
  obtain ⟨L,hL⟩ := (lh_zero.mp hF).2 B hB
  have h1 (x) (hx : x ∈ closure B.domain) : ContDiffAt ℝ 1 u x :=
    (hu.1.contDiffAt (isOpen_ball.mem_nhds (hB hx))).of_le (by simp)
  rw [partials]
  apply graph_linear_gain hb ht hr h1 (hc.mono (subset_closure.trans hB)) hK hL hv
  cases l with
  | nil => simp at hl
  | cons j l => rw [forcing]; exact hs

theorem higherDerivatives : higherDerivativesSpec := by
  intro m D u k ρ hk _ hr hu hw β hb ht
  have gain (j : ℕ) (l : List (Fin m)) (h : j+l.length = k+1) :
      D.LocalHolder (j+1) β (partials u l) := by
    induction j generalizing l with
    | zero =>
      cases l with
      | nil => simp at h
      | cons i l =>
        have he : l.length = k := by simpa using h
        exact highest_gain l (by omega) hr hb ht (by rw [he]; exact hu) hw i
    | succ j ih =>
      apply lh_rebuild (ht.trans hr).le
      · have h1 : D.LocalHolder 1 ρ (partials u l) :=
          lh_partials hr.le l (lh_mono hr.le hu (by omega))
        exact ((lh_succ (n := 0)).mp h1).1
      · intro i
        rw [← partials]
        exact ih (i::l) (by simp; omega)
  exact gain (k+1) [] (by simp)


/-- The geometric hypothesis implies the weak equation by vertical variation. -/
theorem stationary_gain {D : Disk m} {u : E m → ℝ} {k : ℕ} {ρ β : ℝ≥0}
    (hk : 1 ≤ k) (hp : 0 < ρ) (hr : ρ < 1) (hu : D.LocalHolder (k+1) ρ u)
    (hs : StationaryUnit D u) (hb : 0 < β) (ht : β < ρ) :
    D.LocalHolder (k+2) β u :=
  higherDerivatives D u k ρ hk hp hr hu
    (vertical D u (hu.1.of_le (by simp)) hs) β hb ht

end A056.StationaryGraph
