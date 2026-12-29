import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Collar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace FourVolumes.AN05.Collar
variable {n : ℕ} {p : Cn n} {f g : Cn n → ℂ}

private lemma z_mul (j : Fin n) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    partialZ j (fun x => f x * g x) p =
      f p * partialZ j g p + g p * partialZ j f p := by
  simp only [partialZ, partialX, partialY, (hf.fun_mul hg).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_eq_mul]
  ring

private lemma bar_mul (j : Fin n) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    partialZBar j (fun x => f x * g x) p =
      f p * partialZBar j g p + g p * partialZBar j f p := by
  simp only [partialZBar, partialX, partialY, (hf.fun_mul hg).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_eq_mul]
  ring

private lemma z_add (j : Fin n) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    partialZ j (fun x => f x + g x) p = partialZ j f p + partialZ j g p := by
  simp only [partialZ, partialX, partialY, (hf.fun_add hg).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, fderiv_fun_add hf hg,
    add_apply]
  ring

private lemma bar_diff (k : Fin n) (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (partialZBar k f) p := by
  have h (v : Cn n) : DifferentiableAt ℝ (fun x => lineDeriv ℝ f x v) p := by
    have hd : ContDiffAt ℝ 1 (fun x => fderiv ℝ f x v) p :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    apply (hd.differentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [hf.eventually (by simp)] with x hx
    exact (hx.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  unfold partialZBar partialX partialY
  simp only [div_eq_mul_inv]
  exact ((h (Pi.single k 1)).fun_add ((h (Pi.single k Complex.I)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹

private lemma z_congr (j : Fin n) (e : f =ᶠ[𝓝 p] g) :
    partialZ j f p = partialZ j g p := by
  simp only [partialZ, partialX, partialY, e.lineDeriv_eq (𝕜 := ℝ)]

private lemma mixed (j k : Fin n) (hf : ContDiffAt ℝ 2 f p)
    (hg : ContDiffAt ℝ 2 g p) (h : Cn n → ℂ)
    (e : h =ᶠ[𝓝 p] fun x => f x * g x) (hz : g p = 0) :
    partialZ j (partialZBar k h) p =
      f p * partialZ j (partialZBar k g) p +
      partialZBar k g p * partialZ j f p + partialZBar k f p * partialZ j g p := by
  have E : partialZBar k h =ᶠ[𝓝 p] fun x =>
      f x * partialZBar k g x + g x * partialZBar k f x := by
    filter_upwards [eventually_eventually_nhds.mpr e, hf.eventually (by simp),
      hg.eventually (by simp)] with x he a b
    rw [← bar_mul k (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))]
    have eq : h =ᶠ[𝓝 x] fun y => f y * g y := he
    simp only [partialZBar, partialX, partialY, eq.lineDeriv_eq (𝕜 := ℝ)]
  have a := hf.differentiableAt (by norm_num)
  have b := hg.differentiableAt (by norm_num)
  rw [z_congr j E, z_add j (a.fun_mul (bar_diff k hg)) (b.fun_mul (bar_diff k hf)),
    z_mul j a (bar_diff k hg), z_mul j b (bar_diff k hf), hz, zero_mul, zero_add]

private def liftR (u : Cn n → ℝ) : Cn n → ℂ := Complex.ofRealCLM ∘ u

private lemma conj_z {u : Cn n → ℝ} (hu : DifferentiableAt ℝ u p) (j : Fin n) :
    conj (partialZ j (liftR u) p) = partialZBar j (liftR u) p := by
  have d := Complex.ofRealCLM.differentiableAt.comp p hu
  simp only [partialZ, partialZBar, partialX, partialY, liftR, d.lineDeriv_eq_fderiv,
    fderiv_comp p Complex.ofRealCLM.differentiableAt hu, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  simp [map_ofNat]

theorem tangent_change {ρ a δ : Cn n → ℝ} (ha : ContDiffAt ℝ 2 a p)
    (hd : ContDiffAt ℝ 2 δ p) (hp : 0 < a p) (hz : δ p = 0)
    (he : ρ =ᶠ[𝓝 p] fun x => a x * δ x) (v : Cn n) :
    (dz ρ p v = 0 ↔ dz δ p v = 0) ∧
    (dz δ p v = 0 → leviForm ρ p v = (a p : ℂ) * leviForm δ p v) := by
  have A : ContDiffAt ℝ 2 (liftR a) p := Complex.ofRealCLM.contDiff.contDiffAt.comp p ha
  have B : ContDiffAt ℝ 2 (liftR δ) p := Complex.ofRealCLM.contDiff.contDiffAt.comp p hd
  have E : liftR ρ =ᶠ[𝓝 p] fun x => liftR a x * liftR δ x := by
    filter_upwards [he] with x hx
    exact (congrArg Complex.ofReal hx).trans (Complex.ofReal_mul _ _)
  have Z : liftR δ p = 0 := by simp [liftR, hz]
  constructor
  · have h : dz ρ p v = liftR a p * dz δ p v := by
      unfold dz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change partialZ j (liftR ρ) p * v j = _
      rw [z_congr j E, z_mul j (A.differentiableAt (by simp)) (B.differentiableAt (by simp)),
        Z, zero_mul, add_zero, mul_assoc]
      rfl
    rw [h, mul_eq_zero, or_iff_right (show liftR a p ≠ 0 by simp [liftR, hp.ne'])]
  · intro ht
    have hb : ∑ k, partialZBar k (liftR δ) p * conj (v k) = 0 := by
      change ∑ j, partialZ j (liftR δ) p * v j = 0 at ht
      simpa only [map_sum, map_mul, conj_z (hd.differentiableAt (by simp)), map_zero]
        using congrArg (starRingEnd ℂ) ht
    let b := ∑ k, partialZBar k (liftR a) p * conj (v k)
    calc
      _ = liftR a p * leviForm δ p v +
          dz a p v * (∑ k, partialZBar k (liftR δ) p * conj (v k)) + dz δ p v * b := by
        unfold leviForm dz
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold b
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        change partialZ j (partialZBar k (liftR ρ)) p * v j * conj (v k) = _
        rw [mixed j k A B _ E Z]
        unfold liftR
        simp only [Function.comp_def, Complex.ofRealCLM_apply]
        ring
      _ = _ := by rw [hb, ht, mul_zero, zero_mul, add_zero, add_zero]; rfl

def augmented (ρ : Cn n → ℝ) (N : Cn n → Cn n) (z : Cn n × ℝ) :=
  (z.1 + z.2 • N z.1, ρ z.1)

variable {ρ : Cn n → ℝ} {N : Cn n → Cn n} {D : Set (Cn n)}

theorem normal_chart (hr : ContDiffAt ℝ 3 ρ p) (hn : ContDiffAt ℝ 2 N p)
    (h : fderiv ℝ ρ p (N p) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Cn n × ℝ) (Cn n × ℝ),
      ⇑e = augmented ρ N ∧ (p, 0) ∈ e.source ∧
      ContDiffAt ℝ 2 e.symm (e (p, 0)) := by
  let x := (p, (0 : ℝ))
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have d := (a.add (b.smul ((hn.differentiableAt (by simp)).hasFDerivAt.comp x a))).prodMk
    ((hr.differentiableAt (by simp)).hasFDerivAt.comp x a)
  have c : ContDiffAt ℝ 2 (augmented ρ N) x :=
    (contDiffAt_fst.add (contDiffAt_snd.smul (hn.comp x contDiffAt_fst))).prodMk
      ((hr.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp x contDiffAt_fst)
  let L := fderiv ℝ (augmented ρ N) x
  have hl (v : Cn n × ℝ) : L v = (v.1 + v.2 • N p, fderiv ℝ ρ p v.1) := by
    have d' : HasFDerivAt (augmented ρ N) _ x := d
    unfold L
    rw [d'.fderiv]
    simp [x]
  have i : Function.Injective L := by
    intro u v huv
    rw [hl, hl, Prod.mk.injEq] at huv
    have hs := congrArg (fderiv ℝ ρ p) huv.1
    simp only [map_add, map_smul, smul_eq_mul, huv.2, add_right_inj] at hs
    have e := mul_right_cancel₀ h hs
    exact Prod.ext (add_right_cancel (e ▸ huv.1 : u.1 + v.2 • N p = v.1 + v.2 • N p)) e
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨i, LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt (augmented ρ N) (A : _ →L[ℝ] _) x :=
    (c.differentiableAt (by simp)).hasFDerivAt
  exact ⟨c.toOpenPartialHomeomorph _ hA (by simp), rfl,
    c.mem_toOpenPartialHomeomorph_source hA (by simp), c.to_localInverse hA (by simp)⟩

theorem inverse_near_boundary (hc : IsCompact (frontier D)) (hr : RegularDefining D ρ)
    (hn : ∀ p ∈ frontier D, ContDiffAt ℝ 2 N p ∧ fderiv ℝ ρ p (N p) ≠ 0) :
    ∃ P : Cn n → Cn n, ∃ δ : Cn n → ℝ, ∀ p ∈ frontier D,
      ContDiffAt ℝ 2 P p ∧ ContDiffAt ℝ 2 δ p ∧
      (∀ᶠ z : Cn n × ℝ in 𝓝 (p, 0), z.1 ∈ frontier D →
        P (z.1 + z.2 • N z.1) = z.1 ∧ δ (z.1 + z.2 • N z.1) = z.2) ∧
      ∀ᶠ x in 𝓝 p, P x ∈ frontier D ∧ x = P x + δ x • N (P x) := by
  let K := frontier D ×ˢ ({0} : Set ℝ)
  let F := augmented ρ N
  have fixed (z) (hz : z ∈ K) : F z = z := by
    rcases z with ⟨q,s⟩
    obtain ⟨hq, hs⟩ := hz
    change s = 0 at hs
    simp [F, augmented, hs, (hr q hq).2.2.1]
  have inj : InjOn F K := fun x hx y hy e => (fixed x hx).symm.trans (e.trans (fixed y hy))
  have loc (z) (hz : z ∈ K) : ContinuousAt F z ∧ ∃ u ∈ 𝓝 z, InjOn F u := by
    rcases z with ⟨q,s⟩
    obtain ⟨hq, hs⟩ := hz
    change s = 0 at hs
    subst s
    obtain ⟨e, he, hm, -⟩ := normal_chart (hr q hq).1 (hn q hq).1 (hn q hq).2
    unfold F
    rw [← he]
    exact ⟨e.continuousAt hm, e.source, e.open_source.mem_nhds hm, e.injOn⟩
  obtain ⟨U, hu, sub, iu⟩ := inj.exists_isOpen_superset (hc.prod isCompact_singleton)
    (fun x hx => (loc x hx).1) (fun x hx => (loc x hx).2)
  let G := fun x => Function.invFunOn F U (x, 0)
  refine ⟨fun x => (G x).1, fun x => (G x).2, ?_⟩
  intro p hp
  have mem : (p, (0 : ℝ)) ∈ K := ⟨hp, rfl⟩
  have u := hu.mem_nhds (sub mem)
  obtain ⟨e, he, hm, hd⟩ := normal_chart (hr p hp).1 (hn p hp).1 (hn p hp).2
  have ep : e (p, 0) = (p, 0) := by rw [he]; exact fixed _ mem
  rw [ep] at hd
  have es : e.symm (p, 0) = (p, 0) := by simpa only [ep] using e.left_inv hm
  have et : (p, (0 : ℝ)) ∈ e.target := ep ▸ e.map_source hm
  have ct : ContinuousAt (fun x : Cn n => (x, (0 : ℝ))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have ce := hd.continuousAt.comp (f := fun x => (x, (0 : ℝ))) ct
  have lim : Tendsto (fun x => e.symm (x, 0)) (𝓝 p) (𝓝 (p, 0)) := by
    simpa only [ContinuousAt, Function.comp_def, es] using ce
  have right : ∀ᶠ x in 𝓝 p, F (e.symm (x, 0)) = (x, 0) := by
    unfold F
    rw [← he]
    exact ct.eventually (e.eventually_right_inverse et)
  have eg : G =ᶠ[𝓝 p] fun x => e.symm (x, 0) := by
    filter_upwards [lim.eventually (eventually_mem_set.mpr u), right] with x hx ex
    exact (congrArg (Function.invFunOn F U) ex.symm).trans (iu.leftInvOn_invFunOn hx)
  have cg : ContDiffAt ℝ 2 G p :=
    (hd.comp p (show ContDiffAt ℝ 2 (fun x : Cn n => (x, (0 : ℝ))) p from
      contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq eg
  refine ⟨cg.fst, cg.snd, ?_, ?_⟩
  · filter_upwards [u] with z hz hq
    have eq := iu.leftInvOn_invFunOn hz
    change Function.invFunOn F U (z.1 + z.2 • N z.1, ρ z.1) = z at eq
    rw [(hr _ hq).2.2.1] at eq
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · filter_upwards [eg, right, (continuous_fst.continuousAt.tendsto.comp lim).eventually (hr p hp).2.2.2] with x ex hx hq
    change F _ = _ at hx
    rw [ex]
    exact ⟨hq.2.mpr (congrArg Prod.snd hx), (congrArg Prod.fst hx).symm⟩
open MeasureTheory

private lemma uniform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hk : IsCompact K) {Q : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), Q z) :
    ∀ᶠ w in 𝓝 x, ∀ y ∈ K, Q (w,y) := by
  have sub : ({x} : Set X) ×ˢ K ⊆ interior {z | Q z} := by
    rintro ⟨w,y⟩ ⟨hw,hy⟩
    change w = x at hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,oU,_,hx,hy,hs⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [oU.mem_nhds (hx rfl)] with w hw y hy'
  exact interior_subset (hs (show (w,y) ∈ U ×ˢ V from ⟨hw, hy hy'⟩))

section Integral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "J" => Icc (0 : ℝ) 1
local notation "μ" => volume.restrict J

omit [NormedSpace ℝ E] in
private lemma control {F : Cn n × ℝ → E}
    (h : ∀ᶠ x in 𝓝 p, ∀ t ∈ J, ContinuousAt F (x,t)) :
    ∃ S ∈ 𝓝 p, ∃ C : ℝ, ∀ x ∈ S, Integrable (fun t => F (x,t)) μ ∧
      ∀ t ∈ J, ‖F (x,t)‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have c : ContinuousOn F (Metric.closedBall p r ×ˢ J) :=
    fun z hz => (hs hz.1 z.2 hz.2).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p r).prod isCompact_Icc).exists_bound_of_continuousOn c
  refine ⟨_, Metric.closedBall_mem_nhds p hr, C, fun x hx => ⟨?_, fun t ht => hC _ ⟨hx,ht⟩⟩⟩
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact fun t ht => ((hs hx t ht).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem integral_smooth (k : ℕ) (F : Cn n × ℝ → E)
    (h : ∀ t ∈ J, ContDiffAt ℝ k F (p,t)) :
    ContDiffAt ℝ k (fun x => ∫ t in J, F (x,t)) p := by
  induction k generalizing E p with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    have h' := uniform (x := p) (K := J) (Q := fun z => ContDiffAt ℝ 0 F z)
      isCompact_Icc (fun t ht => (h t ht).eventually (by simp))
    obtain ⟨S,hs,C,H⟩ := control (h'.mono fun x hx t ht => (hx t ht).continuousAt)
    refine ⟨interior S ∩ {x | ∀ t ∈ J, ContDiffAt ℝ 0 F (x,t)},
      inter_mem (interior_mem_nhds.mpr hs) h', fun x hx => ContinuousAt.continuousWithinAt ?_⟩
    have u := mem_interior_iff_mem_nhds.mp hx.1
    apply continuousAt_of_dominated (F := fun x t => F (x,t)) (bound := fun _ => C)
    · filter_upwards [u] with y hy using (H y hy).1.aestronglyMeasurable
    · filter_upwards [u] with y hy
      exact (ae_restrict_mem measurableSet_Icc).mono (H y hy).2
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hx.2 t ht).continuousAt.comp (f := fun y => (y,t)) (continuousAt_id.prodMk_nhds continuousAt_const)
  | succ k ih =>
    let A := ContinuousLinearMap.inl ℝ (Cn n) ℝ
    let G := fun z => (fderiv ℝ F z).comp A
    have hd (z) (hz : ContDiffAt ℝ (↑k+1) F z) : ContDiffAt ℝ k G z :=
      hz.fderiv_right_succ.clm_comp contDiffAt_const
    simp only [Nat.cast_succ] at h ⊢
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ?_, ih G (fun t ht => hd _ (h t ht))⟩
    have u := uniform (x := p) (K := J) (Q := fun z => ContDiffAt ℝ (↑k+1) F z)
      isCompact_Icc (fun t ht => (h t ht).eventually (by simp))
    obtain ⟨S,hs,C,H⟩ := control (u.mono fun x hx t ht => (hx t ht).continuousAt)
    obtain ⟨T,ht,B,L⟩ := control (u.mono fun x hx t ht => (hd _ (hx t ht)).continuousAt)
    let V := S ∩ T ∩ {x | ∀ t ∈ J, ContDiffAt ℝ (↑k+1) F (x,t)}
    have hv : V ∈ 𝓝 p := inter_mem (inter_mem hs ht) u
    refine ⟨interior V, interior_mem_nhds.mpr hv, fun x hx => ?_⟩
    have w := mem_interior_iff_mem_nhds.mp hx
    have xm := mem_of_mem_nhds w
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x t => G (x,t))
      (bound := fun _ => B) w
    · filter_upwards [w] with y hy using (H y hy.1.1).1.aestronglyMeasurable
    · exact (H x xm.1.1).1
    · exact (L x xm.1.2).1.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht' y hy using (L y hy.1.2).2 t ht'
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht' y hy
      have a : HasFDerivAt (fun x : Cn n => (x,t)) A y :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      exact ((hy.2 t ht').differentiableAt (by simp)).hasFDerivAt.comp y a
end Integral

variable {P : Cn n → Cn n} {δ : Cn n → ℝ}

def factor (ρ : Cn n → ℝ) (P N : Cn n → Cn n) (x : Cn n) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ ρ (P x + t • (x - P x)) (N (P x))

theorem factor_near (hr : ContDiffAt ℝ 3 ρ p) (hn : ContDiffAt ℝ 2 N p)
    (hpos : 0 < fderiv ℝ ρ p (N p)) (cp : ContDiffAt ℝ 2 P p) (fp : P p = p)
    (he : ∀ᶠ x in 𝓝 p, ρ (P x) = 0 ∧ x = P x + δ x • N (P x)) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 (factor ρ P N) x ∧ 0 < factor ρ P N x ∧
      ρ x = factor ρ P N x * δ x := by
  let path := fun z : Cn n × ℝ => P z.1 + z.2 • (z.1 - P z.1)
  let F := fun z => fderiv ℝ ρ (path z) (N (P z.1))
  have hpath (t : ℝ) : ContDiffAt ℝ 2 path (p,t) := by
    have a := cp.comp (p,t) (contDiffAt_fst (F := ℝ))
    exact a.add (contDiffAt_snd.smul (contDiffAt_fst.sub a))
  have hρ (t : ℝ) : ContDiffAt ℝ 3 ρ (path (p,t)) := by simpa [path, fp]
  have hF (t : ℝ) : ContDiffAt ℝ 2 F (p,t) := by
    have hN : ContDiffAt ℝ 2 N (P p) := fp.symm ▸ hn
    exact (((hρ t).fderiv_right (m := 2) (by norm_num)).comp _ (hpath t)).clm_apply
      ((hN.comp p cp).comp (f := Prod.fst) (p,t) contDiffAt_fst)
  have cf : ContDiffAt ℝ 2 (factor ρ P N) p := by
    have h := integral_smooth 2 F (fun t _ => hF t)
    simpa only [Nat.cast_ofNat, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one] using! h
  have pos : 0 < factor ρ P N p := by simpa [factor,fp] using hpos
  have u := uniform (x := p) (K := Icc (0 : ℝ) 1)
    (Q := fun z => ContDiffAt ℝ 3 ρ (path z) ∧ ContDiffAt ℝ 2 F z)
    isCompact_Icc (fun t _ => ((hpath t).continuousAt.eventually
      ((hρ t).eventually (by simp))).and ((hF t).eventually (by simp)))
  filter_upwards [cf.eventually (by simp), cf.continuousAt.eventually (lt_mem_nhds pos), he, u]
    with x c b e hx
  refine ⟨c,b,?_⟩
  have d (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => ρ (path (x,t))) (F (x,t) * δ x) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have a : HasDerivAt (fun t => path (x,t)) (x - P x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - P x)).const_add (P x)
    have eq : x - P x = δ x • N (P x) := sub_eq_iff_eq_add'.mpr e.2
    have h := ((hx t ht).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a
    rw [eq, map_smul, smul_eq_mul, mul_comm] at h
    exact h
  have i : IntervalIntegrable (fun t => F (x,t) * δ x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    exact (((hx t ht).2.continuousAt.comp (f := fun t => (x,t))
      (continuousAt_const.prodMk_nhds continuousAt_id)).mul continuousAt_const).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d i
  rw [intervalIntegral.integral_mul_const] at h
  simpa [path,e.1, F, factor] using h.symm

abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)
def iso (n : ℕ) : Cn n ≃L[ℝ] Hilb n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm

lemma length_eq (x : Cn n) : euclideanLength x = ‖iso n x‖ :=
  (EuclideanSpace.norm_eq (iso n x)).symm

lemma dist_eq (x y : Cn n) : euclideanDist x y = dist (iso n x) (iso n y) := by
  rw [euclideanDist, length_eq, map_sub, dist_eq_norm]

lemma dot_eq (x y : Cn n) : inner ℝ (iso n x) (iso n y) =
    ∑ j, (star (x j) * y j).re := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℝ (x j) (y j) = _
  rw [real_inner_eq_re_inner ℂ, mul_comm]; rfl

def grad (ρ : Cn n → ℝ) (x : Cn n) : Hilb n :=
  (InnerProductSpace.toDual ℝ (Hilb n)).symm
    ((fderiv ℝ ρ x).comp (iso n).symm.toContinuousLinearMap)

lemma grad_apply (v : Cn n) : inner ℝ (grad ρ p) (iso n v) = fderiv ℝ ρ p v := by
  unfold grad
  rw [InnerProductSpace.toDual_symm_apply]
  simp

lemma grad_ne (h : fderiv ℝ ρ p ≠ 0) : grad ρ p ≠ 0 := by
  intro e
  apply h
  ext v
  rw [← grad_apply, e, inner_zero_left]
  rfl

def normal (ρ : Cn n → ℝ) (p : Cn n) := (iso n).symm (‖grad ρ p‖⁻¹ • grad ρ p)

lemma normal_apply (v : Cn n) : inner ℝ (iso n (normal ρ p)) (iso n v) =
    ‖grad ρ p‖⁻¹ * fderiv ℝ ρ p v := by
  rw [normal, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, grad_apply]

lemma normal_props (hr : ContDiffAt ℝ 3 ρ p) (h : fderiv ℝ ρ p ≠ 0) :
    ContDiffAt ℝ 2 (normal ρ) p ∧ euclideanLength (normal ρ p) = 1 ∧
    0 < fderiv ℝ ρ p (normal ρ p) := by
  have nz := grad_ne h
  have c : ContDiffAt ℝ 2 (grad ρ) p := by
    have d : ContDiffAt ℝ 2 (fun x => (fderiv ℝ ρ x).comp
        (iso n).symm.toContinuousLinearMap) p :=
      (hr.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_comp contDiffAt_const
    exact (InnerProductSpace.toDual ℝ (Hilb n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p d
  refine ⟨(iso n).symm.contDiff.contDiffAt.comp p
    (((c.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul c), ?_, ?_⟩
  · rw [length_eq, normal, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr nz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  · rw [← grad_apply, normal, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr nz)) (pow_pos (norm_pos_iff.mpr nz) _)

lemma normal_dist (hr : RegularDefining D ρ) (hp : p ∈ frontier D) (s : ℝ) :
    euclideanDist (p + s • normal ρ p) p = |s| := by
  have h := (normal_props (hr p hp).1 (hr p hp).2.1).2.1
  rw [length_eq] at h
  rw [euclideanDist, add_sub_cancel_left, length_eq, map_smul, norm_smul, h, mul_one,
    Real.norm_eq_abs]

theorem nearest_normal (hr : RegularDefining D ρ) (hp : p ∈ frontier D) (x : Cn n)
    (hmin : ∀ y ∈ frontier D, euclideanDist x p ≤ euclideanDist x y) :
    ∃ s : ℝ, x = p + s • normal ρ p := by
  obtain ⟨c,d,hz,hf⟩ := hr p hp
  let F := fun y => iso n y - iso n x
  have h : IsLocalExtrOn (fun y => ‖F y‖ ^ 2) {y | ρ y = ρ p} p := by
    left
    change ∀ᶠ y in 𝓝[{y | ρ y = ρ p}] p, ‖F p‖ ^ 2 ≤ ‖F y‖ ^ 2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hf, self_mem_nhdsWithin] with y hy he
    have l := hmin y (hy.2.mpr (Eq.trans he hz))
    rw [dist_eq, dist_eq, dist_comm, dist_comm (iso n x), dist_eq_norm, dist_eq_norm] at l
    exact pow_le_pow_left₀ (norm_nonneg _) l _
  have hF : HasStrictFDerivAt F (iso n).toContinuousLinearMap p :=
    (iso n).hasStrictFDerivAt.sub_const _
  obtain ⟨a,b,hab,he⟩ := h.exists_multipliers_of_hasStrictFDerivAt_1d
    (c.hasStrictFDerivAt (by simp)) ((hasStrictFDerivAt_norm_sq (F p)).comp p hF)
  have hb : b ≠ 0 := by
    intro eb
    subst b
    simp only [zero_smul, add_zero, smul_eq_zero, d, or_false] at he
    exact hab (Prod.ext he rfl)
  have nz := norm_ne_zero_iff.mpr (grad_ne d)
  refine ⟨a * ‖grad ρ p‖ / (b * 2), (iso n).injective ?_⟩
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := (iso n).surjective w
  have hv := DFunLike.congr_fun he v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, F, inner_sub_left,
    zero_apply, smul_eq_mul, two_smul] at hv
  rw [map_add, map_smul, inner_add_left, real_inner_smul_left, normal_apply]
  field_simp
  linarith

def covector (u : Cn n) := (innerSL ℝ (iso n u)).comp (iso n).toContinuousLinearMap

theorem signed_deriv (hr : RegularDefining D ρ) (cp : ContDiffAt ℝ 2 P p)
    (cd : ContDiffAt ℝ 2 δ p)
    (he : ∀ᶠ x in 𝓝 p, P x ∈ frontier D ∧ x = P x + δ x • normal ρ (P x)) :
    HasFDerivAt δ (covector (normal ρ (P p))) p := by
  let W := normal ρ ∘ P
  have hp := he.self_of_nhds.1
  have rc := (hr _ hp).1
  have rn := normal_props rc (hr _ hp).2.1
  have a := (cp.differentiableAt (by simp)).hasFDerivAt
  have b := (cd.differentiableAt (by simp)).hasFDerivAt
  have c := ((rn.1.comp p cp).differentiableAt (by simp)).hasFDerivAt
  have h1 : ρ ∘ P =ᶠ[𝓝 p] fun _ => 0 :=
    he.mono fun x hx => (hr _ hx.1).2.2.1
  have h2 : (fun x => ‖iso n (W x)‖ ^ 2) =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [he] with x hx
    have hh := hr _ hx.1
    rw [← length_eq, show W x = normal ρ (P x) from rfl,
      (normal_props hh.1 hh.2.1).2.1, one_pow]
  have h3 : id =ᶠ[𝓝 p] fun x => P x + δ x • W x := he.mono fun x hx => hx.2
  have A := ((rc.differentiableAt (by simp)).hasFDerivAt.comp p a).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq h1)
  have B := (((iso n).hasFDerivAt.comp p c).norm_sq).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq h2)
  have C := ((a.fun_add (b.fun_smul c)).congr_of_eventuallyEq h3).unique (hasFDerivAt_id p)
  suffices fderiv ℝ δ p = covector (W p) by rw [← show W p = normal ρ (P p) from rfl, ← this]; exact b
  ext v
  have av : fderiv ℝ ρ (P p) (fderiv ℝ P p v) = 0 := DFunLike.congr_fun A v
  have aa : inner ℝ (iso n (W p)) (iso n (fderiv ℝ P p v)) = 0 :=
    (normal_apply _).trans (by rw [av,mul_zero])
  have bv := DFunLike.congr_fun B v
  change (2 : ℕ) • inner ℝ (iso n (W p)) (iso n (fderiv ℝ W p v)) = (0 : ℝ) at bv
  have bb : inner ℝ (iso n (W p)) (iso n (fderiv ℝ W p v)) = 0 := by
    rw [two_smul] at bv
    linarith
  have cv := DFunLike.congr_fun C v
  change fderiv ℝ P p v + (δ p • fderiv ℝ W p v + fderiv ℝ δ p v • W p) = v at cv
  have eq := congrArg (fun y => inner ℝ (iso n (W p)) (iso n y)) cv
  have unit : ‖iso n (W p)‖ = 1 := (length_eq _).symm.trans rn.2.1
  simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, aa, bb,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one, mul_zero, zero_add] at eq
  exact eq

theorem signed_smooth (hr : RegularDefining D ρ) (cp : ContDiffAt ℝ 2 P p)
    (cd : ContDiffAt ℝ 2 δ p)
    (he : ∀ᶠ x in 𝓝 p, P x ∈ frontier D ∧ x = P x + δ x • normal ρ (P x)) :
    ContDiffAt ℝ 3 δ p := by
  have h := hr _ he.self_of_nhds.1
  have cn := (normal_props h.1 h.2.1).1.comp p cp
  have c : ContDiffAt ℝ 2 (fun x => covector (normal ρ (P x))) p :=
    ((innerSL ℝ (E := Hilb n)).contDiff.contDiffAt.comp p
      ((iso n).contDiff.contDiffAt.comp p cn)).clm_comp contDiffAt_const
  have d : ∀ᶠ x in 𝓝 p, HasFDerivAt δ (covector (normal ρ (P x))) x := by
    filter_upwards [cp.eventually (by simp), cd.eventually (by simp),
      eventually_eventually_nhds.mpr he] with x a b e using signed_deriv hr a b e
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr
    ⟨_, ⟨_,d,fun _ hx => hx⟩,c⟩

lemma tube_uniform {Q : Cn n → Prop} (hc : IsCompact (frontier D))
    (h : ∀ p ∈ frontier D, ∀ᶠ x in 𝓝 p, Q x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Tube D r, Q x := by
  have sub : iso n '' frontier D ⊆ interior {y | Q ((iso n).symm y)} := by
    rintro _ ⟨x,hx,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have c := (iso n).symm.continuousAt (x := iso n x)
    have e : ∀ᶠ z in 𝓝 ((iso n).symm (iso n x)), Q z := by simpa using h x hx
    exact c.eventually e
  obtain ⟨r,hr,t⟩ := (hc.image (iso n).continuous).exists_thickening_subset_open
    isOpen_interior sub
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨p,hp,l⟩ := hx
  rw [dist_eq] at l
  have m : iso n x ∈ Metric.thickening r (iso n '' frontier D) :=
    Metric.mem_thickening_iff.mpr ⟨_,⟨p,hp,rfl⟩,l⟩
  have q : Q ((iso n).symm (iso n x)) := interior_subset (s := {y | Q ((iso n).symm y)}) (t m)
  simpa using q

lemma tube_open (D : Set (Cn n)) (r : ℝ) : IsOpen (Tube D r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨p,hp,l⟩
  rw [dist_eq] at l
  filter_upwards [((iso n).continuousAt.dist continuousAt_const).eventually
    (gt_mem_nhds l)] with y hy using ⟨p,hp,by rw [dist_eq]; exact hy⟩

lemma nearest_properties {r : ℝ} (hr : RegularDefining D ρ) (hc : IsCompact (frontier D))
    (left : ∀ p ∈ frontier D, ∀ s : ℝ, |s| < r →
      P (p + s • normal ρ p) = p ∧ δ (p + s • normal ρ p) = s)
    (x : Cn n) (hx : x ∈ Tube D r) :
    P x ∈ frontier D ∧ |δ x| < r ∧ x = P x + δ x • normal ρ (P x) ∧
    euclideanDist x (P x) = |δ x| ∧
    (∀ q ∈ frontier D, q ≠ P x → |δ x| < euclideanDist x q) := by
  obtain ⟨y,hy,ly⟩ := hx
  have c : Continuous (euclideanDist x) := by
    simp_rw [show euclideanDist x = fun y => dist (iso n x) (iso n y) from funext (dist_eq x)]
    exact continuous_const.dist (iso n).continuous
  obtain ⟨p,hp,h⟩ := hc.exists_isMinOn ⟨y,hy⟩ c.continuousOn
  have mn : ∀ q ∈ frontier D, euclideanDist x p ≤ euclideanDist x q := fun _ hq => h hq
  have lt := (mn y hy).trans_lt ly
  have uniq (q) (hq : q ∈ frontier D) (le : euclideanDist x q ≤ euclideanDist x p) :
      P x = q ∧ |δ x| = euclideanDist x q := by
    obtain ⟨s,hs⟩ := nearest_normal hr hq x (fun z hz => le.trans (mn z hz))
    have l : |s| < r := by rw [← normal_dist hr hq, ← hs]; exact le.trans_lt lt
    rw [hs, normal_dist hr hq, (left q hq s l).2]
    exact ⟨(left q hq s l).1, rfl⟩
  obtain ⟨s,hs⟩ := nearest_normal hr hp x mn
  have ls : |s| < r := by rw [← normal_dist hr hp, ← hs]; exact lt
  obtain ⟨e,d⟩ := left p hp s ls
  rw [← hs] at e d
  refine ⟨e.symm ▸ hp, d.symm ▸ ls, by rw [e,d]; exact hs, ?_, ?_⟩
  · rw [e]; exact (uniq p hp le_rfl).2.symm
  · intro q hq ne
    rw [(uniq p hp le_rfl).2]
    exact lt_of_not_ge fun l => ne (uniq q hq l).1.symm

def LocalData (D : Set (Cn n)) (ρ : Cn n → ℝ) (P : Cn n → Cn n) (δ : Cn n → ℝ)
    (x : Cn n) : Prop :=
  ContDiffAt ℝ 2 P x ∧ ContDiffAt ℝ 3 δ x ∧ (x ∈ D ↔ δ x < 0) ∧
  HasFDerivAt δ (covector (normal ρ (P x))) x ∧
  ContDiffAt ℝ 2 (factor ρ P (normal ρ)) x ∧ 0 < factor ρ P (normal ρ) x ∧
  ρ x = factor ρ P (normal ρ) x * δ x

lemma local_data (hr : RegularDefining D ρ) (hp : p ∈ frontier D)
    (cp : ContDiffAt ℝ 2 P p) (cd : ContDiffAt ℝ 2 δ p) (fp : P p = p)
    (he : ∀ᶠ x in 𝓝 p, P x ∈ frontier D ∧ x = P x + δ x • normal ρ (P x)) :
    ∀ᶠ x in 𝓝 p, LocalData D ρ P δ x := by
  have h := hr p hp
  have hn := normal_props h.1 h.2.1
  have fac := factor_near h.1 hn.1 hn.2.2 cp fp (δ := δ)
    (he.mono fun _ hx => ⟨(hr _ hx.1).2.2.1,hx.2⟩)
  filter_upwards [cp.eventually (by simp), cd.eventually (by simp),
    eventually_eventually_nhds.mpr he, fac, h.2.2.2] with x a b e f g
  refine ⟨a, signed_smooth hr a b e, ?_, signed_deriv hr a b e, f⟩
  rw [g.1, f.2.2]
  exact ⟨fun l => lt_of_not_ge fun h => l.not_ge (mul_nonneg f.2.1.le h), mul_neg_of_pos_of_neg f.2.1⟩

theorem exists_collar : Expected := by
  intro n D ρ _ bounded hr
  have hc : IsCompact (frontier D) :=
    bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hn (p) (hp : p ∈ frontier D) := normal_props (hr p hp).1 (hr p hp).2.1
  obtain ⟨P,δ,H⟩ := inverse_near_boundary (N := normal ρ) hc hr
    (fun p hp => ⟨(hn p hp).1, (hn p hp).2.2.ne'⟩)
  have fixed (p) (hp : p ∈ frontier D) : P p = p ∧ δ p = 0 := by
    simpa using (H p hp).2.2.1.self_of_nhds hp
  have localH (p) (hp : p ∈ frontier D) : ∀ᶠ x in 𝓝 p, LocalData D ρ P δ x :=
    local_data hr hp (H p hp).1 (H p hp).2.1 (fixed p hp).1 (H p hp).2.2.2
  obtain ⟨r,hr0,hu⟩ := tube_uniform hc localH
  have u : ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ frontier D,
      P (p + s • normal ρ p) = p ∧ δ (p + s • normal ρ p) = s := by
    have h := uniform (x := (0 : ℝ)) (Q := fun z : ℝ × Cn n => z.2 ∈ frontier D →
      P (z.2 + z.1 • normal ρ z.2) = z.2 ∧ δ (z.2 + z.1 • normal ρ z.2) = z.1)
      hc (fun p hp => (continuous_swap.continuousAt (x := ((0 : ℝ),p))).eventually
        (H p hp).2.2.1)
    exact h.mono fun _ hs p hp => hs p hp hp
  obtain ⟨s,hs,us⟩ := Metric.mem_nhds_iff.mp u
  let R := min s r
  have hR := lt_min hs hr0
  have left (p) (hp : p ∈ frontier D) (t : ℝ) (ht : |t| < R) :
      P (p + t • normal ρ p) = p ∧ δ (p + t • normal ρ p) = t :=
    us (show t ∈ Metric.ball (0 : ℝ) s by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht (min_le_left _ _)) p hp
  have data (x) (hx : x ∈ Tube D R) : LocalData D ρ P δ x := by
    obtain ⟨p,hp,l⟩ := hx
    exact hu x ⟨p,hp,l.trans_le (min_le_right _ _)⟩
  refine ⟨R,normal ρ,P,δ,factor ρ P (normal ρ),hR,⟨tube_open D R,?_,?_⟩,
    fun x hx => (data x hx).2.2.2.2,?_⟩
  · intro p hp
    refine ⟨(hn p hp).1,(hn p hp).2.1,fun t ht => ⟨⟨p,hp,?_⟩,left p hp t ht⟩⟩
    rw [normal_dist hr hp]; exact ht
  · intro x hx
    obtain ⟨a,b,c,d,-⟩ := data x hx
    obtain ⟨hp,l,e,f,g⟩ := nearest_properties hr hc left x hx
    refine ⟨a,b,hp,l,e,c,f,g,fun v => ?_⟩
    rw [d.fderiv, ← dot_eq]
    rfl
  · intro p hp v
    obtain ⟨_,b,_,_,c,d,_⟩ := (localH p hp).self_of_nhds
    exact tangent_change c (b.of_le (by norm_num)) d (fixed p hp).2
      ((localH p hp).mono fun _ hx => hx.2.2.2.2.2.2) v

end FourVolumes.AN05.Collar
