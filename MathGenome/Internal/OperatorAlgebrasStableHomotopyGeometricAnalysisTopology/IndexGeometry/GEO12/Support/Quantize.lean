import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_05
import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff
open Set MeasureTheory JointExpansions.AN19
namespace IndexGeometry.GEO12.Quantize
open Psi

theorem quantize : Specs.IndexGeometry.GEO12.Quantize.quantize := by
  rintro M hM D T m σ ⟨C,a,ha,hσ⟩
  obtain ⟨K,_,hc,hk⟩ := BundleCalculus.quantize_conditional C.src C.dst m a ha
  obtain ⟨P,hP,_⟩ := LocalCalculus.action hM C hc
  exact ⟨P,C,K,a,hP,hc,hk,hσ⟩

theorem localized : Specs.IndexGeometry.GEO12.Quantize.localized := by
  intro M hM D T m σ hσ f g hf hg
  obtain ⟨P,hP⟩ := quantize hM hσ
  obtain ⟨F,G,_,hG,h,hs⟩ := LocalCalculus.cutoff hM hP f g hf hg
  refine ⟨_,h,fun u => ⟨(hs u).1,fun hu => ?_⟩⟩
  have hz : G u = 0 := by
    apply Subtype.ext
    funext x
    rw [hG]
    by_cases hx : u.val x = 0
    · rw [hx, smul_zero]; rfl
    have hn := Set.disjoint_left.mp hu (subset_closure (show x ∈ {z | u.val z ≠ 0} from hx))
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]; rfl
  simp [hz]

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Sobolev.Scale

theorem compact_of_mapping (hm : Specs.IndexGeometry.GEO12.Quantize.mapping) :
    Specs.IndexGeometry.GEO12.Quantize.compact := by
  intro M hM D T P d ν A B s t X Y h
  have hh : ∃ m, IsClassical m P ∧ t < s-m := by
    rcases h with ⟨C,K,hP,hK⟩ | h
    · exact ⟨s-t-1,⟨C,K,hP,hK.1,fun i a b =>
        (Bolker.smooth_classical (hK.2 i a b) _).1⟩,by linarith⟩
    · exact h
  obtain ⟨m,hP,ht⟩ := hh
  obtain ⟨Z⟩ := model_exists (d := d) hM B (s-m)
  obtain ⟨L,hL⟩ := hm hM hP ν X Z
  obtain ⟨J,hJ,he⟩ := compact_inclusion hM Z Y ht
  refine ⟨J.comp L,?_,hJ.comp_clm L⟩
  intro f x hx
  rw [ContinuousLinearMap.comp_apply,he]
  exact hL f x hx

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Bookkeeping SobolevCore WeightedMapping
open private decay major majorInt constK scale kernel rp meas young integralMap agreement
  integrand from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
open private w W W_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
variable {n : ℕ}

private lemma freeze (l : List (E n)) (f : E n → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partials l f) ∧
    partials (l.map (fun v => (v,(0 : E n)))) (fun z => f z.1) =
      fun z => partials l f z.1 := by
  induction l with
  | nil => exact ⟨hf,rfl⟩
  | cons v l ih =>
    have hd := ih.1.fderiv_right (m := ∞) (by simp)
    refine ⟨hd.clm_apply contDiff_const,?_⟩
    rw [List.map_cons]
    change (fun z => fderiv ℝ (partials _ _) z (v,0)) = _
    rw [ih.2]
    funext z
    rw [show (fun z : E n × E n => partials l f z.1) = partials l f ∘ Prod.fst from rfl,
      fderiv_comp _ (ih.1.differentiable (by simp) _) differentiableAt_fst, fderiv_fst]
    rfl

private lemma vertical (v : E n) (f : E n → ℂ) (hf : ContDiff ℝ ∞ f) :
    (fun z : E n × E n => fderiv ℝ (fun p : E n × E n => f p.1) z (0,v)) = 0 := by
  funext z
  rw [show (fun p : E n × E n => f p.1) = f ∘ Prod.fst from rfl,
    fderiv_comp _ (hf.differentiable (by simp) _) differentiableAt_fst, fderiv_fst]
  exact map_zero (fderiv ℝ f z.1)

private lemma frozenBound {N : ℕ} {D : ℝ} {x ξ : E n} (f : E n → ℂ)
    (hf : ContDiff ℝ ∞ f) (hD : 0 ≤ D)
    (h : ∀ α, degree α ≤ N → ‖partials (coords α) f x‖ ≤ D) :
    Bound N D 0 (fun z => f z.1) (x,ξ) := by
  intro α β hab
  have len (γ : MI n) : (coords γ).length = degree γ := by
    simp [coords,List.length_flatMap, degree, List.sum_ofFn, ← List.ofFn_eq_map]
  unfold mixed
  cases he : coords β with
  | nil =>
    have e : degree β = 0 := by rw [← len,he]; rfl
    simp only [List.map_nil,List.append_nil,(freeze (coords α) f hf).2,e,Nat.cast_zero,
      sub_zero,Real.rpow_zero,mul_one]
    exact h α (by omega)
  | cons v vs =>
    have hz (l : List (E n × E n)) : partials l 0 = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        change (fun z => fderiv ℝ (partials l 0) z a) = _
        rw [ih]
        simp; rfl
    have hv (l : List (E n)) (u : E n) :
        partials ((u::l).map (fun w => ((0 : E n),w))) (fun z => f z.1) = 0 := by
      induction l generalizing u with
      | nil => exact vertical u f hf
      | cons b l ih =>
        change (fun z => fderiv ℝ (partials (List.map _ (b::l)) _) z (0,u)) = _
        rw [ih b]
        simp; rfl
    unfold partials
    rw [List.foldr_append, ← partials, ← partials, hv, hz]
    simp only [Pi.zero_apply,norm_zero]
    exact mul_nonneg hD (Real.rpow_nonneg (rp ξ).le _)

private lemma baseKernel {K : Set (E n)} (hK : IsCompact K) {N : ℕ} {B m : ℝ}
    (s : ℝ) {a : Sym n} (ha : ContDiff ℝ ∞ a) (hs : ∀ x ξ, x ∉ K → a (x,ξ) = 0)
    (hB : 0 ≤ B) (hb : BaseBound K N B m a) (η ξ : E n) :
    ‖kernel s m a η ξ‖ ≤ constK n N s m (volume.real K) * B * major s m N (η-ξ) := by
  let f := fun x => a (x,ξ)
  have hf : ContDiff ℝ ∞ f := ha.comp (contDiff_id.prodMk contDiff_const)
  have hx := rp ξ
  have hz := rp (η-ξ)
  have hy := rp η
  have hd := decay hK (m := 0) (B := B * rho ξ ^ m) ξ (η-ξ) N
    (fun z => f z.1) (hf.comp contDiff_fst) (fun x h => hs x ξ h)
    (fun x h => frozenBound f hf (by positivity) (hb x h ξ))
  rw [Real.rpow_zero,mul_one] at hd
  have hw := C01_02.weight_add (s-m) ξ (η-ξ)
  rw [add_sub_cancel] at hw
  simp only [kernel, norm_mul, w, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hy.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  apply le_of_mul_le_mul_left _ (pow_pos hz N)
  have h := mul_le_mul hw hd (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ ‖scale n‖ * rho ξ ^ (-s) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · unfold f
    ring
  · rw [major, Real.rpow_sub hz, Real.rpow_natCast, constK]
    have he : rho ξ ^ (s-m) * rho ξ ^ m * rho ξ ^ (-s) = 1 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, sub_add_cancel, add_neg_cancel, Real.rpow_zero]
    field_simp
    linear_combination (B * volume.real K * ‖scale n‖) * he

private lemma baseIntegrable {K : Set (E n)} (hK : IsCompact K) {N : ℕ} {B m : ℝ}
    {a : Sym n} (ha : Continuous a) (hs : ∀ x ξ, x ∉ K → a (x,ξ) = 0)
    (hb : BaseBound K N B m a) (φ : TestSpace (⊤ : TopologicalSpace.Opens (E n))) :
    Integrable (integrand a φ) (volume.prod volume) := by
  let F := fourierSchwartz n (P102.U4.testToSchwartz n ℂ φ)
  have he : ⇑F = fourier φ := TemperedTransform.forward_apply _
  have hc : Continuous (fourier φ) := he ▸ F.continuous
  have h1 : Integrable (K.indicator (fun _ => B)) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine (h1.mul_prod ((W m F).integrable (μ := volume)).norm).mono'
    (show Continuous (integrand a φ) by
      unfold integrand dot
      exact Continuous.mul (by fun_prop) (ha.mul (hc.comp continuous_snd))).aestronglyMeasurable ?_
  filter_upwards [] with ⟨x,ξ⟩
  simp only [integrand, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, W_apply, norm_mul, w, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (rp ξ).le _), he, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have e : coords (0 : MI n) = [] := List.length_eq_zero_iff.mp (by
      simp [coords, List.length_flatMap])
    simpa only [e,partials,List.foldr_nil] using hb x hx ξ 0 (by simp [degree])
  · simp [Set.indicator_of_notMem hx, hs x ξ hx]

theorem schur : Specs.IndexGeometry.GEO12.Quantize.schur := by
  intro n s m K hK
  obtain ⟨N,hN⟩ := exists_nat_gt ((n:ℝ) + |s-m|)
  let D := (eLpNorm (@major n s m N) 1 volume).toReal
  let C := constK n N s m (volume.real K)
  have hC : 0 ≤ C := by unfold C constK; positivity
  refine ⟨N,C * D,mul_nonneg hC ENNReal.toReal_nonneg,?_⟩
  intro a ha hs B hB hb
  have hi := majorInt (n := n) s m N hN
  have hk := meas s m a ha.continuous
  have h := baseKernel hK s ha hs hB hb
  obtain ⟨L,hL⟩ := integralMap hk hi (mul_nonneg hC hB) h
  obtain ⟨e,he⟩ := SobolevCore.core n
  obtain ⟨ha₁,hc₁,hr₁,hn₁,_⟩ := he s
  obtain ⟨ha₂,hc₂,hr₂,hn₂,_⟩ := he (s-m)
  refine ⟨fun u => e (s-m) (L ((e s).symm u)), ?_, ?_, ?_⟩
  · intro u v z c hz
    have eq : (e s).symm z = (e s).symm u + c • (e s).symm v := by
      apply (e s).injective
      apply Subtype.ext
      rw [ha₁,hc₁,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hz]
    dsimp only
    rw [eq,map_add,map_smul,ha₂,hc₂]
  · intro u
    let g := (e s).symm u
    dsimp only
    rw [hn₂, Equiv.symm_apply_apply, hn₁, Lp.norm_def, eLpNorm_congr_ae (hL g)]
    exact (young hk hi (mul_nonneg hC hB) h g).2.2.trans_eq
      (by change C * B * D * ‖g‖ = C * D * B * ‖g‖; ring)
  · intro φ u hu
    exact agreement (e := e s) (e' := e (s-m)) hr₁ hr₂ L hL φ
      (baseIntegrable hK ha.continuous hs hb φ) u hu
end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Sobolev.Scale ClosedDuality
variable {M : Manifold} (hM : Closed M) {D T : SmoothBundle M ℂ}
  {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s t : ℝ}
  (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B t)

include hM in
theorem smoothMap :
    ∃ e : D.sections →ₗ[ℂ] X.V, DenseRange e ∧
      ∀ (f : D.sections) x, Regular ν f.val (X.e.symm x).val ↔ e f = x := by
  have ex (f : D.sections) : ∃ x : X.V, Regular ν f.val (X.e.symm x).val := by
    obtain ⟨u,hu,hm⟩ := smooth_regular hM A ν f
    refine ⟨X.e ⟨u,hm s⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    exact hu
  choose e he using ex
  have heq (f : D.sections) (x : X.V) :
      Regular ν f.val (X.e.symm x).val ↔ e f = x :=
    ⟨fun h => X.e.symm.injective (Subtype.ext (regular_unique (he f) h)),fun h => h ▸ he f⟩
  have comb (f g : D.sections) (c : ℂ) : e (f + c • g) = e f + c • e g := by
    have hr (u : D.sections) := regular_repr hM A ν (X.e.symm (e u)) u (he u)
    let : CompactSpace (bundleAtlas D hM).Base := hM.1
    have eq := repr_sum (hr f) (hr g) (hr (f + c • g)) c (by
      intro a y i
      simp [fieldSection,show ∀ z : ℂ, Sobolev.complexify z = z from fun _ => rfl])
    apply mc_inj hM A X
    have h := mc_comb hM A X (e f) (e g) 1 c
    rw [one_smul,map_one,one_smul,show scalarHom ℂ c = c from rfl] at h
    rw [h]
    unfold mc
    rw [eq,coords_combine,one_smul]
  have add (f g : D.sections) : e (f + g) = e f + e g := by simpa using comb f g 1
  have hz : e 0 = 0 := by simpa using (add 0 0).symm
  let F : D.sections →ₗ[ℂ] X.V := {
    toFun := e
    map_add' := add
    map_smul' := fun c g => by simpa [hz] using comb 0 g c }
  refine ⟨F,?_,heq⟩
  apply (model_dense hM A ν X).mono
  rintro x ⟨f,hf⟩
  exact ⟨f,(heq f x).mp hf⟩

include hM in
theorem extendEstimate (P : Action D T) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val → Regular ν (P f).val (Y.e.symm y).val →
        ‖y‖ ≤ C * ‖x‖) :
    ∃ L, ExtendsAction ν X Y P L ∧ ‖L‖ ≤ C := by
  obtain ⟨e,hd,he⟩ := smoothMap hM ν X
  obtain ⟨g,_,hg⟩ := smoothMap hM ν Y
  have hb (f : D.sections) : ‖(g.comp P) f‖ ≤ C * ‖e f‖ :=
    h f _ _ ((he f _).mpr rfl) ((hg _ _).mpr rfl)
  refine ⟨(g.comp P).extendOfNorm e,?_,LinearMap.opNorm_extendOfNorm_le hd hc hb⟩
  intro f x hx
  rw [← (he f x).mp hx,LinearMap.extendOfNorm_eq hd ⟨C,hb⟩]
  exact (hg _ _).mpr rfl

include hM in
theorem extensionNorm {P : Action D T} {L : X.V →L[ℂ] Y.V}
    (hl : ExtendsAction ν X Y P L) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val → Regular ν (P f).val (Y.e.symm y).val →
        ‖y‖ ≤ C * ‖x‖) : ‖L‖ ≤ C := by
  obtain ⟨e,hd,he⟩ := smoothMap hM ν X
  apply L.opNorm_le_bound hc
  intro x
  have hs := isClosed_le L.continuous.norm ((continuous_const (y := C)).mul continuous_id.norm)
  apply closure_minimal _ hs (hd x)
  rintro _ ⟨f,rfl⟩
  have hf := (he f _).mpr rfl
  exact h f _ _ hf (hl f _ hf)

include hM in
theorem extensionSub {P Q : Action D T} {L K : X.V →L[ℂ] Y.V}
    (hl : ExtendsAction ν X Y P L) (hk : ExtendsAction ν X Y Q K) :
    ExtendsAction ν X Y (P-Q) (L-K) := by
  obtain ⟨g,_,hg⟩ := smoothMap hM ν Y
  intro f x hx
  rw [hg,LinearMap.sub_apply,map_sub,(hg _ _).mp (hl f x hx),(hg _ _).mp (hk f x hx)]
  rfl

include hM in
theorem extendPath (P : ℝ → Action D T)
    (h : ∀ r ∈ Icc (0:ℝ) 1, ∃ L, ExtendsAction ν X Y (P r) L)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val →
      Regular ν ((P r - P u) f).val (Y.e.symm y).val →
      ‖y‖ ≤ C * dist r u * ‖x‖) :
    ∃ L : ℝ → X.V →L[ℂ] Y.V, ContinuousOn L (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ExtendsAction ν X Y (P t) (L t) := by
  choose! L hl using h
  refine ⟨L,?_,hl⟩
  apply LipschitzOnWith.continuousOn (K := ⟨C,hc⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro r hr u hu
  rw [dist_eq_norm]
  exact extensionNorm hM ν X Y (extensionSub hM ν X Y (hl r hr) (hl u hu))
    (mul_nonneg hc dist_nonneg) (hb r hr u hu)

theorem pointwisePath {m : ℝ} {σ : ℝ → Symbol D T} (hM : Closed M)
    (h : SmoothPath m σ) :
    ∃ P : ℝ → Action D T, ∀ t ∈ Icc (0:ℝ) 1, PrincipalSymbol m (P t) (σ t) := by
  obtain ⟨C,a,ha,_⟩ := h
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    quantize hM (σ := σ t) (m := m) ⟨C,a t,ha t ht⟩
  choose! P hp using hh
  exact ⟨P,hp⟩

/- Assemble bounds on individual chart components. The constant is the Euclidean
norm of the finite list of bounds, also for an empty base or rank zero. -/
include hM in
theorem patchEstimate (P : Action D T)
    (h : ∀ i : Fin B.count × Fin T.rank, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : D.sections) (x : X.V) (y : Y.V),
        Regular ν f.val (X.e.symm x).val → Regular ν (P f).val (Y.e.symm y).val →
        ‖mc hM B Y y i‖ ≤ C * ‖mc hM A X x‖) :
    ∃ L, ExtendsAction ν X Y P L := by
  choose C hc hb using h
  let R := Real.sqrt (∑ i, C i ^ 2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  suffices ∃ L, ExtendsAction ν X Y P L ∧ ‖L‖ ≤ R from
    this.imp fun _ hl => hl.1
  apply extendEstimate hM ν X Y P hr
  intro f x y hx hy
  have hh : ‖mc hM B Y y‖ ≤ R * ‖mc hM A X x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)),
      PiLp.norm_sq_eq_of_L2, mul_pow, show R ^ 2 = ∑ i, C i ^ 2 from
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i f x y hx hy) 2
  rw [mc_norm,mc_norm,mul_left_comm R] at hh
  exact (mul_le_mul_iff_right₀ (factor_pos M.dim)).mp hh


include hM in
theorem changePartition {A' : Sobolev.Partition D univ} (Z : Sobolev.Scale.Model d A' s) :
    ∃ J : X.V →L[ℂ] Z.V, ∀ x, (Z.e.symm (J x)).val = (X.e.symm x).val := by
  obtain ⟨e,C,hc,h⟩ := norms M hM ℂ D d A A' s
  let move (x : X.V) := Z.e ⟨(X.e.symm x).val, e ▸ (X.e.symm x).property⟩
  have hm (x) : (Z.e.symm (move x)).val = (X.e.symm x).val := by simp [move]
  have comb (x y : X.V) (c : ℂ) : move (x + c • y) = move x + c • move y := by
    apply Z.e.symm.injective
    apply Subtype.ext
    apply action_ext
    intro f
    rw [hm,Z.action,hm,hm,X.action]
  have add (x y : X.V) : move (x+y) = move x + move y := by simpa using comb x y 1
  have hz : move 0 = 0 := by simpa using (add 0 0).symm
  let J : X.V →ₗ[ℂ] Z.V := {
    toFun := move
    map_add' := add
    map_smul' := fun c x => by simpa [hz] using comb 0 x c }
  have hb (x) : ‖J x‖ ≤ C * ‖x‖ := by
    have hi := (h _ (X.e.symm x).property).2
    have he := Z.norm (Z.e.symm (move x))
    rw [hm,Z.e.apply_symm_apply] at he
    rw [he,X.norm (X.e.symm x),X.e.apply_symm_apply,← ENNReal.ofReal_mul hc.le] at hi
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (norm_nonneg _))).mp hi
  exact ⟨J.mkContinuous C hb,hm⟩

include hM in
theorem transferExtension {A' : Sobolev.Partition D univ} {B' : Sobolev.Partition T univ}
    {X' : Sobolev.Scale.Model d A' s} {Y' : Sobolev.Scale.Model d B' t}
    {P : Action D T} {L : X'.V →L[ℂ] Y'.V} (hl : ExtendsAction ν X' Y' P L) :
    ∃ K, ExtendsAction ν X Y P K := by
  obtain ⟨I,hi⟩ := changePartition hM X X'
  obtain ⟨J,hj⟩ := changePartition hM Y' Y
  refine ⟨J.comp (L.comp I),?_⟩
  intro f x hx
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hj]
  apply hl
  rwa [hi]


include hM in
theorem outputPartition (C : Presentation D T) :
    ∃ (Q : Sobolev.Partition T univ) (j : Fin Q.count → C.atlas.Index),
      ∀ k, Q.center k = C.center (j k) ∧
        tsupport (Q.cut k) ⊆ C.base ⁻¹' (C.atlas.chart (j k)).source ∧
        tsupport (localCut hM Q k) ⊆ patch C.atlas (j k) := by
  classical
  have := hM.1
  let U (i : C.atlas.Index) := C.base ⁻¹' (C.atlas.chart i).source
  have ho (i) : IsOpen (U i) := (C.atlas.chart i).open_source.preimage C.base.continuous
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr (C.atlas.cover (C.base x)))
  let j (k : Fin S.card) := (S.equivFin.symm k).val
  have cover : univ ⊆ ⋃ k, U (j k) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨h,hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨S.equivFin ⟨i,h⟩, by simpa [j] using hx'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun k => U (j k)) (fun _ => ho _) cover
  let Q : Sobolev.Partition T univ := {
    count := S.card
    center := fun k => C.center (j k)
    cut := fun k => ρ k
    smooth := fun k => (ρ k).contMDiff.contMDiffOn
    nonneg := fun k x _ => ρ.nonneg k x
    subordinate := fun k x hx =>
      ⟨(C.domain _ x (hρ k hx)).1.1,(C.domain _ x (hρ k hx)).2⟩
    unity := fun x hx => by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx }
  refine ⟨Q,j,fun k => ⟨rfl,hρ k,?_⟩⟩
  let e := bundleChart T hM (Q.center k)
  have hs : tsupport (Q.cut k) ⊆ e.source :=
    fun x hx => (bundleSource T hM _ x).mpr (Q.subordinate k hx)
  have hc := (isClosed_tsupport (Q.cut k)).isCompact.image_of_continuousOn
    (e.continuousOn.mono hs)
  apply Subset.trans (b := e '' tsupport (Q.cut k)) (closure_minimal _ hc.isClosed)
  · rintro _ ⟨x,hx,rfl⟩
    have hu : C.base x ∈ (C.atlas.chart (j k)).source := hρ k hx
    have eq : e x = C.atlas.chart (j k) (C.base x) := by
      ext l
      exact (C.coordinates (j k) x hu l).symm
    rw [eq]
    exact (C.atlas.chart (j k)).map_source hu
  · intro y hy
    have ht := (cutSupp hM Q k).2 (subset_tsupport _ hy)
    change e.target.indicator (fun z => (Q.cut k (e.symm z) : ℂ)) y ≠ 0 at hy
    rw [indicator_of_mem ht] at hy
    exact ⟨e.symm y, subset_tsupport _ (Complex.ofReal_ne_zero.mp hy), e.right_inv ht⟩


/-- One output test and one row suffice. The input partition is arbitrary. -/
def ComponentEstimate : Prop :=
  ∀ {M : Manifold} (hM : Closed M) {D T : SmoothBundle M ℂ}
    (C : Presentation D T) {m : ℝ} (K : BundleKernel C.src C.dst)
    (P : Action D T), ClassicalKernel m K → Acts C K P →
    ∀ {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B (s-m))
    (i : C.atlas.Index) (k : Fin B.count) (a : Fin T.rank),
    B.center k = C.center i →
    tsupport (B.cut k) ⊆ C.base ⁻¹' (C.atlas.chart i).source →
    tsupport (localCut hM B k) ⊆ patch C.atlas i →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val → Regular ν (P f).val (Y.e.symm y).val →
      ‖mc hM B Y y (k,a)‖ ≤ R * ‖mc hM A X x‖

theorem mapping_of_component (h : ComponentEstimate) :
    Specs.IndexGeometry.GEO12.Quantize.mapping := by
  rintro M hM D T m P ⟨C,K,hp,hk⟩ d ν A B s X Y
  obtain ⟨Q,j,hj⟩ := outputPartition hM C
  obtain ⟨Z⟩ := model_exists (d := d) hM Q (s-m)
  obtain ⟨L,hl⟩ := patchEstimate hM ν X Z P (fun i =>
    h hM C K P hk hp ν X Z (j i.1) i.1 i.2 (hj i.1).1 (hj i.1).2.1 (hj i.1).2.2)
  exact transferExtension hM ν X Y hl

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Sobolev.Scale ClosedDuality Fredholm SobolevCore BundleCalculus
open P102.U4 (WholeTests testToSchwartz)
open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open Filter Topology

/-- Localization for a rectangular matrix, allowing different source and target ranks. -/
lemma entrySymbol {n p q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q}
    {T : FrameBundle A p} {K : BundleKernel D T} {m : ℝ} (hk : IsBundlePsi m K)
    {i j : A.Index} (a : Fin p) (b : Fin q) (χ : TestSpace (patch A i))
    (η : TestSpace (patch A j)) (sep : i = j ∨ Separated χ η) :
    ∃ d : Sym n, IsSymbol univ m d ∧ (∀ x ∉ tsupport χ, ∀ ξ, d (x,ξ) = 0) ∧
      ∀ u v : WholeTests n ℂ,
        K.val i j a b (productTest (cutBy χ v) (cutBy η u)) = testPairing (Op d u) v := by
  rcases sep with rfl | sep
  · obtain ⟨p,L,hp,hL,h⟩ := ProperAction.local_rectangle (hk.2 i a b) χ η
    obtain ⟨d,hd,hs,e⟩ := ProperAction.localized_amplitude hp hL χ η
    exact ⟨d,hd,hs,fun u v => (h u v).1.trans (e u v)⟩
  let W := {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
    (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    refine inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1) ?_
    exact ((((A.chart i).continuousAt_symm hz.1.1).comp (continuousAt_fst (p := z))).prodMk
      (((A.chart j).continuousAt_symm hz.1.2).comp (continuousAt_snd (p := z)))).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds hz.2)
  have sub : tsupport χ ×ˢ tsupport η ⊆ W := fun _ hz =>
    ⟨⟨χ.tsupport_subset hz.1,η.tsupport_subset hz.2⟩,sep _ hz.1 _ hz.2⟩
  obtain ⟨f,hf,ef⟩ := hk.1 i j a b
  obtain ⟨g,hg,eg⟩ := PositiveSquare.extend_smooth ho
    (χ.hasCompactSupport.prod η.hasCompactSupport) sub hf
  obtain ⟨p,hp,ep⟩ := ProperAction.smooth_amplitude hg ⊤ m
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨d,hd,hs,e⟩ := ProperAction.localized_amplitude hp hL (ambientTest χ) (ambientTest η)
  refine ⟨d,hd,hs,fun u v => ?_⟩
  let w := productTest (cutBy χ v) (cutBy η u)
  have hw : tsupport w ⊆ tsupport χ ×ˢ tsupport η := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change v z.1 * χ z.1 * (u z.2 * η z.2) ≠ 0 at hz
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩
  rw [ef _ (hw.trans sub),← e u v,kernelAction,ep L hL]
  apply integral_congr_ae
  filter_upwards with z
  change f z * w z = g z * w z
  by_cases h : w z = 0
  · simp [h]
  rw [eg (hw (subset_tsupport _ h))]

variable {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M) (C : Presentation D T)
  {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s m : ℝ}

include hM in
lemma patchBack (j : C.atlas.Index) {t} (ht : t ∈ patch C.atlas j) :
    t ∈ patch (bundleAtlas D hM) (C.center j) ∧
    (bundleChart D hM (C.center j)).symm t = LocalCalculus.backPoint C j t := by
  let e := bundleChart D hM (C.center j)
  let x := LocalCalculus.backPoint C j t
  have hx := LocalCalculus.back_mem C j ht
  have he : x ∈ e.source := (bundleSource D hM _ x).mpr (C.domain j x hx).1
  have eq : e x = t := by
    have h : e x = C.atlas.chart j (C.base x) := by ext l; exact (C.coordinates j x hx l).symm
    rw [h]
    unfold x LocalCalculus.backPoint
    rw [C.base.apply_symm_apply,(C.atlas.chart j).right_inv ht]
  exact ⟨eq ▸ e.map_source he, (congrArg e.symm eq.symm).trans (e.left_inv he)⟩

def widen (hM : Closed M) (C : Presentation D T) {j : C.atlas.Index}
    (η : TestSpace (patch C.atlas j)) :
    TestSpace (patch (bundleAtlas D hM) (C.center j)) :=
  ⟨η,η.contDiff,η.hasCompactSupport,fun _ h => (patchBack hM C j (η.tsupport_subset h)).1⟩


open BundleProductKernel (single action_single)
open LocalCalculus (values pairSection fitsDst)
variable (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B (s-m))

include hM in
lemma blockData {K : BundleKernel C.src C.dst} (hk : IsBundlePsi m K)
    (P : Action D T) (hp : Psi.Acts C K P) {i j : C.atlas.Index}
    (a : Fin T.rank) (b : Fin D.rank) (χ : TestSpace (patch C.atlas i))
    (η : TestSpace (patch C.atlas j)) (sep : i = j ∨ Separated χ η) :
    ∃ F : Ambient (localization hM A) D.rank → Hilbert M.dim, Continuous F ∧
      ∀ (f : D.sections) (x : X.V), Regular ν f.val (X.e.symm x).val →
      ∃ z : D.sections, sectionSupport z ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
        (∀ u, C.base u ∈ (C.atlas.chart j).source →
          D.coord (C.center j) u (z.val u) = Pi.single b
            (η (C.atlas.chart j (C.base u)) * D.coord (C.center j) u (f.val u) b)) ∧
        ∀ v : WholeTests M.dim ℂ,
          synth (s-m) (F (mc hM A X x)) (testToSchwartz M.dim ℂ v) =
            pairSection C (fitsDst C) i (single a (cutBy χ v)) (P z) := by
  let : CompactSpace (bundleAtlas D hM).Base := hM.1
  obtain ⟨p,hp',hs,he⟩ := entrySymbol hk a b χ η sep
  obtain ⟨L,hc,hl⟩ := symbol_map hp' χ.hasCompactSupport hs s
  let θ := widen hM C (larger η)
  refine ⟨fun w => L (reconstruct (localization hM A) s (frames D hM) b θ w),
    hc.comp (reconstruct_cont _ _ _ _ _),?_⟩
  intro f x hx
  let hf := smooth_fieldSection hM (E := D) f
  let φ := ambientTest (cutSection hf θ b)
  have eq : reconstruct (localization hM A) s (frames D hM) b θ (mc hM A X x) =
      J s (testToSchwartz M.dim ℂ φ) := by
    unfold mc
    erw [reconstruct_coords (Sobolev.Scale.localization hM A) (chartMember hM A s (X.e.symm x)) b θ]
    apply raw_regular (regular_repr hM A ν _ f hx)
    · intro t
      change θ t * chartValue (fieldSection hM f.val) _ t b = _
      simp [chartValue,t.property]
    · intro t ht
      change θ t * chartValue (fieldSection hM f.val) _ t b = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (θ.tsupport_subset h)),zero_mul]
  obtain ⟨z,hz,ez⟩ := LocalCalculus.realizeTest C j b (cutBy η φ)
  refine ⟨z,hz,?_,?_⟩
  · intro u hu
    funext c
    rw [← ez u hu c]
    by_cases h : c = b
    · subst c
      simp only [single,if_true,Pi.single_eq_same]
      let t := C.atlas.chart j (C.base u)
      change θ t * chartValue (fieldSection hM f.val) (C.center j) t b * η t = η t * _
      by_cases ht : t ∈ tsupport η
      · have ht' := patchBack hM C j (η.tsupport_subset ht)
        rw [show θ t = 1 from larger_eq η t ht,one_mul,mul_comm]
        simp only [chartValue,ht'.1,indicator_of_mem]
        change _ * Sobolev.complexify (D.coord _ ((bundleChart D hM (C.center j)).symm t)
          (f.val _) b) = _
        rw [ht'.2,LocalCalculus.back_chart C j hu]
        rfl
      · simp [image_eq_zero_of_notMem_tsupport ht]
    · simp [single,h]
  · intro v
    dsimp only
    rw [eq,hl]
    change testPairing (Op p φ) v = _
    rw [← he,← BundleProductKernel.action_single K i j a b]
    exact hp i j z hz _ ez _

lemma sumInputs {ι : Type} [Fintype ι] (j : ι → C.atlas.Index)
    (η : ∀ k, TestSpace (patch C.atlas (j k)))
    (one : ∀ x, ∑ k, liftCut C.atlas (j k) (η k) x = 1) (f : D.sections)
    (z : ι → Fin D.rank → D.sections)
    (hz : ∀ k b, sectionSupport (z k b) ⊆ C.base ⁻¹' (C.atlas.chart (j k)).source)
    (ez : ∀ k b u, C.base u ∈ (C.atlas.chart (j k)).source →
      D.coord (C.center (j k)) u ((z k b).val u) = Pi.single b
        (η k (C.atlas.chart (j k) (C.base u)) * D.coord (C.center (j k)) u (f.val u) b)) :
    ∑ k, ∑ b, z k b = f := by
  apply Subtype.ext
  funext u
  simp only [Submodule.coe_sum,Finset.sum_apply]
  have h (k) : ∑ b, (z k b).val u = liftCut C.atlas (j k) (η k) (C.base u) • f.val u := by
    by_cases hu : C.base u ∈ (C.atlas.chart (j k)).source
    · apply (D.coord (C.center (j k)) u).injective
      rw [map_sum,map_smul,liftCut,indicator_of_mem hu]
      simp_rw [ez k _ u hu]
      funext c
      rw [Finset.sum_apply,Fintype.sum_eq_single c]
      · rw [Pi.single_eq_same]; rfl
      · exact fun b hb => Pi.single_eq_of_ne (Ne.symm hb) _
    · rw [liftCut,indicator_of_notMem hu,zero_smul]
      exact Finset.sum_eq_zero fun b _ => by
        by_contra hn
        exact hu (hz k b (subset_closure hn))
  simp_rw [h]
  rw [← Finset.sum_smul,one,one_smul]


include hM in
lemma outputPiece (f : T.sections) (y : Y.V) (hy : Regular ν f.val (Y.e.symm y).val)
    (i : C.atlas.Index) (k : Fin B.count) (a : Fin T.rank)
    (e : B.center k = C.center i) (h : tsupport (localCut hM B k) ⊆ patch C.atlas i)
    (g : Hilbert M.dim)
    (hg : ∀ v : WholeTests M.dim ℂ,
      synth (s-m) g (testToSchwartz M.dim ℂ v) =
        pairSection C (fitsDst C) i (single a (cutBy
          (⟨localCut hM B k,(localCut hM B k).contDiff,(localCut hM B k).hasCompactSupport,h⟩ :
            TestSpace (patch C.atlas i)) v)) f) :
    mc hM B Y y (k,a) = factor M.dim • g := by
  let : CompactSpace (bundleAtlas T hM).Base := hM.1
  let u := chartMember hM B (s-m) (Y.e.symm y)
  have hr : RepresentsSection (fieldSection hM (E := T) f.val) u.val :=
    regular_repr hM B ν _ f hy
  suffices ht : Piece (s-m) (u.val.val (B.center k) a) (localCut hM B k) g from
    congrArg (fun w : Hilbert M.dim => factor M.dim • w) ht.raw.choose_spec
  intro v
  rw [hg]
  erw [(JointAnalysis.AN11.localize_spec (u.val.val (B.center k) a) (localCut hM B k)).2 v]
  refine Eq.trans ?_ (eval_section hr a (cutBy (localCut hM B k) v)).symm
  unfold pairSection
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single a]
  · simp only [BundleProductKernel.single,if_true]
    apply integral_congr_ae
    filter_upwards with t
    change values C T i f a t * (v t * localCut hM B k t) =
      chartValue (fieldSection hM (E := T) f.val) (B.center k) t a * (v t * localCut hM B k t)
    by_cases ht : t ∈ tsupport (localCut hM B k)
    · have ht' := patchBack hM (LocalCalculus.reversePair C) i (h ht)
      apply congrArg (fun w : ℂ => w * (v t * localCut hM B k t))
      suffices hval : values C T i f a t = chartValue (fieldSection hM (E := T) f.val) (C.center i) t a from
        hval.trans (congrArg (fun j => chartValue (fieldSection hM (E := T) f.val) j t a) e.symm)
      have hh : t ∈ patch (bundleAtlas T hM) (C.center i) := ht'.1
      simp only [chartValue,hh,dif_pos]
      change _ = Sobolev.complexify (T.coord (C.center i) ((bundleChart T hM (C.center i)).symm t)
        (f.val _) a)
      rw [show (bundleChart T hM (C.center i)).symm t = LocalCalculus.backPoint C i t from ht'.2]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · intro b hb
    simp [BundleProductKernel.single,hb,testPairing]

include hM in
lemma componentFormula {K : BundleKernel C.src C.dst} (hk : IsBundlePsi m K)
    (P : Action D T) (hp : Psi.Acts C K P) (i : C.atlas.Index)
    (k : Fin B.count) (a : Fin T.rank) (e : B.center k = C.center i)
    (h : tsupport (localCut hM B k) ⊆ patch C.atlas i) :
    ∃ F : Ambient (localization hM A) D.rank → Hilbert M.dim, Continuous F ∧
      ∀ (f : D.sections) (x : X.V) (y : Y.V),
        Regular ν f.val (X.e.symm x).val → Regular ν (P f).val (Y.e.symm y).val →
        mc hM B Y y (k,a) = F (mc hM A X x) := by
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization C.atlas
  let χ : TestSpace (patch C.atlas i) :=
    ⟨localCut hM B k,(localCut hM B k).contDiff,(localCut hM B k).hasCompactSupport,h⟩
  obtain ⟨j,η,one,sep⟩ := Fredholm.split χ L
  choose F hc hf using fun l b => blockData hM C ν X hk P hp a b χ (η l) (sep l)
  refine ⟨fun w => factor M.dim • ∑ l, ∑ b, F l b w,
    (continuous_finsetSum Finset.univ fun l _ => continuous_finsetSum Finset.univ fun b _ => hc l b).const_smul (factor M.dim),?_⟩
  intro f x y hx hy
  choose z hz ez he using fun l b => hf l b f x hx
  apply outputPiece hM C ν Y _ y hy i k a e h
  intro v
  simp_rw [synth_sum,he]
  rw [← sumInputs C j η one f z hz ez]
  simp only [map_sum]
  rfl


private lemma homogeneousBound {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (F : U → V) (hc : Continuous F) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : U, (∀ c : ℂ, F (c • x) = c • F x) → ‖F x‖ ≤ R * ‖x‖ := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) 1 zero_lt_one
  refine ⟨2 / δ,by positivity,?_⟩
  intro x hx
  have hz : F 0 = 0 := by simpa using hx 0
  by_cases he : x = 0
  · simp [he,hz]
  let c := δ / (2 * ‖x‖)
  have hp := norm_pos_iff.mpr he
  have hc' : 0 < c := by unfold c; positivity
  have e : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_of_nonneg hc'.le]
  have ht : dist ((c : ℂ) • x) 0 < δ := by
    rw [dist_zero_right,norm_smul,e]
    unfold c
    field_simp
    linarith
  have hh := h ht
  rw [hz,dist_zero_right,hx,norm_smul,e] at hh
  unfold c at hh
  field_simp at hh ⊢
  nlinarith

theorem componentEstimate : ComponentEstimate := by
  intro M hM D T C m K P hk hp d ν A B s X Y i k a e _ h
  have hb : IsBundlePsi m K := ⟨hk.1,fun j b c => (hk.2 j b c).1⟩
  obtain ⟨F,hc,hf⟩ := componentFormula hM C ν X Y hb P hp i k a e h
  obtain ⟨R,hR,hr⟩ := homogeneousBound F hc
  obtain ⟨u,_,hu⟩ := smoothMap hM ν X
  obtain ⟨v,_,hv⟩ := smoothMap hM ν Y
  refine ⟨R,hR,?_⟩
  intro f x y hx hy
  rw [hf f x y hx hy]
  apply hr
  intro c
  have h1 : Regular ν (c • f).val (X.e.symm (c • x)).val := by
    rw [hu,map_smul,(hu f x).mp hx]
  have h2 : Regular ν (P (c • f)).val (Y.e.symm (c • y)).val := by
    rw [hv,map_smul,map_smul,(hv _ _).mp hy]
  have hx' : mc hM A X (c • x) = c • mc hM A X x := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hM A X x x c 0
  have hy' : mc hM B Y (c • y) = c • mc hM B Y y := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hM B Y y y c 0
  rw [← hx',← hf _ _ _ h1 h2,hy',← hf f x y hx hy]
  rfl

theorem mapping : Specs.IndexGeometry.GEO12.Quantize.mapping :=
  mapping_of_component componentEstimate

theorem compact : Specs.IndexGeometry.GEO12.Quantize.compact :=
  compact_of_mapping mapping

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Bookkeeping Filter Topology
variable {n : ℕ}
private abbrev cylinder (n : ℕ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set (E n × E n))

private lemma smoothBasePartials {a : ℝ → Sym n}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2) (cylinder n))
    (l : List (E n)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n =>
      partials l (fun x => a z.1 (x,z.2.2)) z.2.1) (cylinder n) := by
  induction l with
  | nil => exact ha
  | cons v l ih =>
    have hd : UniqueDiffOn ℝ (cylinder n) :=
      (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
    refine ((ih.fderivWithin hd (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ),v,(0 : E n))))).congr ?_
    rintro ⟨t,x,ξ⟩ hx
    have ht := (ih.differentiableOn (by simp) _ hx).hasFDerivWithinAt
    have h := ht.comp_hasFDerivAt (f := fun y => (t,id y,ξ)) (x := x)
      ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const ξ x))) (Eventually.of_forall fun _ => ⟨hx.1,trivial⟩)
    exact congrArg (fun L : E n →L[ℝ] ℂ => L v) h.fderiv

private lemma partialSub (f g : E n → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (E n)) : partials l (fun x => f x - g x) =
      fun x => partials l f x - partials l g x := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (partials l _) x v = _
    rw [ih,fderiv_fun_sub ((freeze l f hf).1.differentiable (by simp) x)
      ((freeze l g hg).1.differentiable (by simp) x)]
    rfl

private lemma partialScale (f : E n → ℂ) (hf : ContDiff ℝ ∞ f)
    (l : List (E n)) (c : ℝ) : partials l (fun x => c • f x) =
      fun x => c • partials l f x := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (partials l _) x v = _
    rw [ih,fderiv_fun_const_smul ((freeze l f hf).1.differentiable (by simp) x)]
    rfl

private lemma sliceSmooth {a : ℝ → Sym n}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2) (cylinder n))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ξ : E n) :
    ContDiff ℝ ∞ (fun x => a t (x,ξ)) := by
  apply contDiffOn_univ.mp
  exact ha.comp (f := fun x => (t,x,ξ)) (by fun_prop) (fun _ _ => ⟨ht,trivial⟩)

private lemma compactPartialBound {a : ℝ → Sym n}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2) (cylinder n))
    (l : List (E n)) {K : Set (E n)} (hk : IsCompact K) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ x ∈ K,
      ∀ ξ : E n, ‖ξ‖ ≤ R →
        ‖partials l (fun y => a t (y,ξ) - a u (y,ξ)) x‖ ≤ C * dist t u := by
  have hc : Convex ℝ (cylinder n) := (convex_Icc _ _).prod (convex_univ)
  have h := ((smoothBasePartials ha l).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).locallyLipschitzOn hc
  have hK := (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc).prod (hk.prod (isCompact_closedBall (0 : E n) R))
  obtain ⟨C,hC⟩ := (h.mono (show Icc (0:ℝ) 1 ×ˢ (K ×ˢ Metric.closedBall (0 : E n) R)
    ⊆ cylinder n from fun _ hx => ⟨hx.1,trivial⟩)).exists_lipschitzOnWith_of_compact hK
  refine ⟨C,C.coe_nonneg,?_⟩
  intro t ht u hu x hx ξ hξ
  have he : (x,ξ) ∈ K ×ˢ Metric.closedBall (0 : E n) R := ⟨hx,by simpa using hξ⟩
  rw [partialSub _ _ (sliceSmooth ha ht ξ) (sliceSmooth ha hu ξ)]
  rw [← dist_eq_norm]
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using
    hC.dist_le_mul (t,x,ξ) ⟨ht,he⟩ (u,x,ξ) ⟨hu,he⟩

private lemma radialReduction {R : ℝ} (hR : 1 ≤ R) (ξ : E n) :
    ∃ (r : ℝ) (η : E n), 1 ≤ r ∧ ‖η‖ ≤ R ∧ (r = 1 ∨ ‖η‖ = R) ∧
      ξ = r • η ∧ r / rho ξ ∈ Icc (1/(1+R)) 1 := by
  have hρ : 0 < rho ξ := by unfold rho; positivity
  have hsq : rho ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hu : rho ξ ≤ 1 + ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  have hl : ‖ξ‖ ≤ rho ξ := by nlinarith [norm_nonneg ξ]
  have hr : 0 < R := by linarith
  by_cases h : ‖ξ‖ ≤ R
  · refine ⟨1,ξ,le_rfl,h,Or.inl rfl,(one_smul ℝ ξ).symm,?_,?_⟩
    · exact one_div_le_one_div_of_le hρ (by linarith)
    · rw [div_le_iff₀ hρ]; nlinarith
  have hn : 0 < ‖ξ‖ := by linarith
  let r := ‖ξ‖ / R
  have hp : 0 < r := by unfold r; positivity
  have he : r * R = ‖ξ‖ := div_mul_cancel₀ _ hr.ne'
  have h1 : 1 ≤ r := (le_div_iff₀ hr).mpr (by linarith)
  have eq : ‖r⁻¹ • ξ‖ = R := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← he,inv_mul_cancel_left₀ hp.ne']
  refine ⟨r,r⁻¹ • ξ,h1,eq.le,Or.inr eq,(smul_inv_smul₀ hp.ne' ξ).symm,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith
  · rw [div_le_iff₀ hρ]; nlinarith

/-- The same Lipschitz constant works at every frequency, even for negative order. -/
theorem pathBaseBound {a : ℝ → Sym n} {m R : ℝ}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2) (cylinder n))
    (hR : 1 ≤ R)
    (hom : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ξ, ‖ξ‖ = R → ∀ r : ℝ, 1 ≤ r →
      a t (x,r • ξ) = (r ^ m : ℝ) • a t (x,ξ))
    {K : Set (E n)} (hk : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      BaseBound K N (C * dist t u) m (a t - a u) := by
  have hr : 0 < R := by linarith
  have hc : ContinuousOn (fun z : ℝ => z ^ m) (Icc (1/(1+R)) 1) :=
    continuousOn_id.rpow_const (fun z hz => Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) hz.1)))
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  choose C hC h using fun α : Fin n → Fin (N+1) =>
    compactPartialBound ha (coords (fun i => (α i).val)) hk R
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨max B 0 * |D|,by positivity,?_⟩
  intro t ht u hu x hx ξ α hα
  let β : Fin n → Fin (N+1) := fun i => ⟨α i,Nat.lt_succ_of_le
    (le_trans (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hα)⟩
  obtain ⟨r,η,h1,he,hcase,eq,hd⟩ := radialReduction hR ξ
  have hp : 0 < r := by linarith
  have hρ : 0 < rho ξ := by unfold rho; positivity
  have hb : r ^ m ≤ |D| * rho ξ ^ m := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hρ m),← Real.div_rpow hp.le hρ.le]
    exact (le_abs_self _).trans ((hD _ hd).trans (le_abs_self _))
  have scale (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (y : E n) :
      a v (y,ξ) = (r ^ m : ℝ) • a v (y,η) := by
    rw [eq]
    rcases hcase with h' | h'
    · simp [h']
    exact hom v hv y η h' r h1
  have ef : (fun y => (a t - a u) (y,ξ)) =
      fun y => (r ^ m : ℝ) • (a t (y,η) - a u (y,η)) := by
    funext y
    rw [Pi.sub_apply,scale t ht,scale u hu,smul_sub]
  rw [ef,partialScale _ ((sliceSmooth ha ht η).sub (sliceSmooth ha hu η)),norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  have hc' := (h β t ht u hu x hx η he).trans
    (mul_le_mul_of_nonneg_right ((hB (mem_range_self β)).trans (le_max_left B 0)) dist_nonneg)
  exact (mul_le_mul hb hc' (norm_nonneg _) (by positivity)).trans_eq (by ring)


variable {U : TopologicalSpace.Opens (E n)}

def chartPath (u : TestSpace U) (χ : E n → ℂ) (a : ℝ → Sym n) (t : ℝ) : Sym n :=
  fun z => χ z.2 * (u z.1 * a t z)

private lemma smoothChartPath (u : TestSpace U) {χ : E n → ℂ} (hc : SymbolCutoff χ)
    {a : ℝ → Sym n} (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2)
      (Icc 0 1 ×ˢ ((U : Set _) ×ˢ {ξ | ξ ≠ 0}))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => chartPath u χ a z.1 z.2) (cylinder n) := by
  intro z hz
  by_cases hx : z.2.1 ∈ tsupport u
  · by_cases hξ : z.2.2 = 0
    · apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      have he : ∀ᶠ ξ in 𝓝 z.2.2, χ ξ = 0 := hξ.symm ▸ hc.2.1
      filter_upwards [(show ContinuousAt (fun w : ℝ × E n × E n => w.2.2) z by fun_prop).eventually he] with w hw
      exact show χ w.2.2 * _ = 0 by rw [show χ w.2.2 = 0 from hw,zero_mul]
    have ht := u.tsupport_subset hx
    refine ((hc.1.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt).mul
      (((u.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffWithinAt).mul ?_)
    apply (ha z ⟨hz.1,ht,hξ⟩).mono_of_mem_nhdsWithin
    have ho : IsOpen ((U : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}) :=
      U.isOpen.prod (isClosed_singleton (x := (0 : E n))).isOpen_compl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd.preimage_mem_nhds (ho.mem_nhds (show z.2 ∈ (U : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0} from ⟨ht,hξ⟩)))] with w hw hw'
    exact ⟨hw.1,hw'⟩
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ y in 𝓝 z.2.1, y ∉ tsupport u := (isClosed_tsupport u).isOpen_compl.mem_nhds hx
    filter_upwards [(show ContinuousAt (fun w : ℝ × E n × E n => w.2.1) z by fun_prop).eventually he]
      with w hw
    simp [chartPath,image_eq_zero_of_notMem_tsupport (show w.2.1 ∉ tsupport u from hw)]

theorem chartPathBound (u : TestSpace U) {χ : E n → ℂ} (hc : SymbolCutoff χ)
    {a : ℝ → Sym n} {m : ℝ}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2)
      (Icc 0 1 ×ˢ ((U : Set _) ×ˢ {ξ | ξ ≠ 0})))
    (hom : ∀ t ∈ Icc (0:ℝ) 1, HomogeneousOn U m (a t)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      BaseBound (tsupport u) N (C * dist t v) m (chartPath u χ a t - chartPath u χ a v) := by
  obtain ⟨R,hR⟩ := hc.2.2
  apply pathBaseBound (smoothChartPath u hc ha) (le_max_left 1 (R+1)) _ u.hasCompactSupport N
  intro t ht x ξ hξ r hr
  have hx : R < ‖ξ‖ := by rw [hξ]; exact lt_max_of_lt_right (by linarith)
  have hr' : R < ‖r • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) hr)
  by_cases h : x ∈ tsupport u
  · have hn : ξ ≠ 0 := norm_pos_iff.mp (hξ.symm ▸ lt_max_of_lt_left zero_lt_one)
    simp only [chartPath,hR _ hx,hR _ hr',one_mul,
      hom t ht x (u.tsupport_subset h) ξ hn r (by linarith),mul_smul_comm]
  · simp [chartPath,image_eq_zero_of_notMem_tsupport h]

/-- The local Schur estimate specialized to differences of two members of
a radially excised homogeneous family, with constant independent of time. -/
theorem chartPathSchur (u : TestSpace U) {χ : E n → ℂ} (hc : SymbolCutoff χ)
    {a : ℝ → Sym n} {m : ℝ}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2)
      (Icc 0 1 ×ˢ ((U : Set _) ×ˢ {ξ | ξ ≠ 0})))
    (hom : ∀ t ∈ Icc (0:ℝ) 1, HomogeneousOn U m (a t)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∃ L : SobolevSpace n s → SobolevSpace n (s-m),
        (∀ f, sobolevNorm (L f) ≤ C * dist t v * sobolevNorm f) ∧
        ∀ (φ : TestSpace (⊤ : TopologicalSpace.Opens (E n))) (f : SobolevSpace n s),
          (∀ ψ, f.val ψ = testPairing φ ψ) → ∀ ψ : SchwartzTests n,
            (L f).val ψ = testPairing (Op (chartPath u χ a t - chartPath u χ a v) φ) ψ := by
  obtain ⟨N,C,hC,h⟩ := schur n s m _ u.hasCompactSupport
  obtain ⟨B,hB,hb⟩ := chartPathBound u hc ha hom N
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro t ht v hv
  have hd (r) (hr : r ∈ Icc (0:ℝ) 1) : ContDiff ℝ ∞ (chartPath u χ a r) := by
    apply contDiffOn_univ.mp
    exact (smoothChartPath u hc ha).comp (f := fun z => (r,z))
      (by fun_prop) (fun _ _ => ⟨hr,trivial⟩)
  obtain ⟨L,_,hL,he⟩ := h _ ((hd t ht).sub (hd v hv))
    (by intro x ξ hx; simp [chartPath,image_eq_zero_of_notMem_tsupport hx])
    _ (mul_nonneg hB dist_nonneg) (hb t ht v hv)
  exact ⟨L,fun f => by rw [mul_assoc C B]; exact hL f,
    fun φ f hf ψ => (he φ f hf ψ).2⟩

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Sobolev.Scale BundleCalculus
variable {M : Manifold} {D T : SmoothBundle M ℂ} (C : Presentation D T)
  (W : Cutoffs C.atlas) {m : ℝ}

lemma activeCuts (hM : Closed M) : ∃ J : Finset W.I, ∀ k, (W.block k).Nonempty → k ∈ J := by
  classical
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  have hf : {k | (W.block k ∩ univ).Nonempty}.Finite :=
    W.finite.finite_nonempty_inter_compact isCompact_univ
  exact ⟨hf.toFinset,fun k hk => hf.mem_toFinset.mpr (by simpa using hk)⟩

lemma sumActs (J : Finset W.I) (hj : ∀ k, (W.block k).Nonempty → k ∈ J)
    {K : W.I → BundleKernel C.src C.dst} (hs : W.Supported K)
    (P : W.I → Action D T) (hp : ∀ k, Psi.Acts C (K k) (P k)) :
    Psi.Acts C hs.sumKernel (∑ k ∈ J, P k) := by
  intro i j f hf u hu v
  change bundleKernelAction hs.sumKernel i j u v =
    (LocalCalculus.pairSection C (LocalCalculus.fitsDst C) i v) ((∑ k ∈ J, P k) f)
  rw [LinearMap.sum_apply,map_sum]
  have eq (a b) : hs.sumKernel.val i j a b (productTest (v a) (u b)) =
      ∑ k ∈ J, (K k).val i j a b (productTest (v a) (u b)) := by
    change (∑' k, (K k).val i j a b (productTest (v a) (u b))) = _
    apply tsum_eq_sum
    intro k hk
    by_contra hn
    obtain ⟨z,_,hz⟩ := hs k i j a b _ hn
    exact hk (hj k ⟨_,hz.1⟩)
  unfold bundleKernelAction
  simp_rw [eq]
  calc
    _ = ∑ a, ∑ k ∈ J, ∑ b, (K k).val i j a b (productTest (v a) (u b)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hp k i j f hf u hu v

def ContinuousFamily (m : ℝ) (P : ℝ → Action D T) :=
  ∀ {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B (s-m)),
    ∃ L : ℝ → X.V →L[ℂ] Y.V, ContinuousOn L (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ExtendsAction ν X Y (P t) (L t)

lemma continuousSum (hM : Closed M) {ι : Type} (J : Finset ι)
    (P : ι → ℝ → Action D T) (h : ∀ k, ContinuousFamily m (P k)) :
    ContinuousFamily m (fun t => ∑ k ∈ J, P k t) := by
  intro d ν A B s X Y
  choose L hc hl using fun k => h k ν X Y
  refine ⟨fun t => ∑ k ∈ J, L k t,continuousOn_finsetSum _ fun k _ => hc k,?_⟩
  intro t ht f x hx
  obtain ⟨g,_,hg⟩ := smoothMap hM ν Y
  rw [hg,LinearMap.sum_apply,map_sum,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (hg _ _).mp (hl k t ht f x hx)

theorem assemblePath (hM : Closed M) {σ : ℝ → Psi.Symbol D T}
    {a : ℝ → BundleCalculus.Field C.atlas T.rank D.rank}
    (ha : ∀ t ∈ Icc (0:ℝ) 1, BundleCalculus.Symbol C.src C.dst m (a t) ∧ Represents C (a t) (σ t))
    (P : W.I → ℝ → Action D T) (hc : ∀ k, ContinuousFamily m (P k))
    (hk : ∀ t ∈ Icc (0:ℝ) 1, ∃ K : W.I → BundleKernel C.src C.dst,
      W.Supported K ∧ W.WeightedPrincipal K m (a t) ∧
        ∀ k, ClassicalKernel m (K k) ∧ Psi.Acts C (K k) (P k t)) :
    ∃ Q : ℝ → Action D T, (∀ t ∈ Icc (0:ℝ) 1, PrincipalSymbol m (Q t) (σ t)) ∧
      ContinuousFamily m Q := by
  obtain ⟨J,hj⟩ := activeCuts C W hM
  refine ⟨_,?_,continuousSum hM J P hc⟩
  intro t ht
  obtain ⟨K,hs,hw,hk'⟩ := hk t ht
  obtain ⟨_,hcl,hp⟩ := assembleQuantization Change.framePrincipal hs (ha t ht).1
    (fun k => (hk' k).1) hw
  exact ⟨C,hs.sumKernel,a t,sumActs C W J hj hs _ (fun k => (hk' k).2),hcl,hp,(ha t ht).2⟩

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open BundleCalculus KernelLimit ProperAction AmplitudeReduction Filter Topology
variable {n : ℕ} {U : TopologicalSpace.Opens (E n)} {m : ℝ}

/-- Exact right cutoff, so that the time-dependent part of the action is
precisely the Fourier operator estimated by chartPathSchur. -/
theorem exactChart {a : Sym n} (hh : HomogeneousOn U m a)
    (hd : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0}))
    {χ : E n → ℂ} (hc : SymbolCutoff χ) (u v : TestSpace U)
    (hv : ∀ x ∈ tsupport u, ∀ᶠ y in 𝓝 x, v y = 1) :
    let f : Sym n := fun z => χ z.2 * (u z.1 * a z)
    ∃ K : Kernel U, IsClassicalPsi m K ∧ kernelSupport K ⊆ tsupport u ×ˢ tsupport v ∧
      HasLeftSymbol m K f ∧ PrincipalHomogeneous U m f (fun z => u z.1 * a z) ∧
      ∀ φ ψ : TestSpace U, kernelAction K φ ψ = testPairing (Op f (Fredholm.cutBy v
        (Fredholm.ambientTest φ))) ψ := by
  intro f
  have pr : PrincipalHomogeneous U m f (fun z => u z.1 * a z) :=
    homogeneousCut (by
      intro x hx ξ hn r hr
      simp only [hh x hx ξ hn r hr,mul_smul_comm,Function.comp_apply])
      ((u.contDiff.comp contDiff_fst).contDiffOn.mul hd) hc
  obtain ⟨c,b,hb,he⟩ := pr
  have hf : IsSymbol U m f := hb.1
  let w := fun z : E n × E n => v z.2
  have hw : ContDiff ℝ ∞ w := v.contDiff.comp contDiff_snd
  have hp := cut_amp hw.contDiffOn hf
  obtain ⟨K,hK,_⟩ := distributionLimit hp
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude hf)
  have hl : HasLeftSymbol m K f := by
    refine ⟨hf,A,hA,?_⟩
    have hq : IsAmplitude U m (cut w f - left f) := by
      rw [show ProperAction.cut w f - left f = ProperAction.cut (fun z => w z - 1) f from by
        funext z; simp [ProperAction.cut,left,sub_mul]]
      exact cut_amp (hw.contDiffOn.sub contDiffOn_const) hf
    apply away hq (kernel_sub hp (leftAmplitude hf) hK hA)
    intro x _
    rw [baseSupport,mem_closure_iff_frequently,not_frequently]
    by_cases hx : x ∈ tsupport u
    · filter_upwards [continuousAt_snd.eventually (hv x hx)] with z hz
      simp [ProperAction.cut,w,left,hz]
    · filter_upwards [continuousAt_fst.eventually ((isClosed_tsupport u).isOpen_compl.eventually_mem hx)]
        with z hz
      simp [ProperAction.cut,f,left,image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨k,hk,hpair,_⟩ := regular hp hK
  have hpsi : IsPsi m K := ⟨⟨k,hk,hpair⟩,fun x hx =>
    ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,ProperAction.cut w f,hp,hK⟩⟩
  refine ⟨K,⟨hpsi,fun x hx => ⟨U,hx,f,⟨K,⟨le_rfl,fun _ => rfl⟩,hl⟩,c,b,hb⟩⟩,
    ?_,hl,⟨c,b,hb,he⟩,?_⟩
  · let g : Sym n := fun z => χ z.2 * a z
    let d := fun z : E n × E n => u z.1 * v z.2
    have eq : ProperAction.cut w f = ProperAction.cut d g := by funext z; unfold ProperAction.cut d w f g; ring
    rw [eq] at hK
    intro z hz
    by_contra hn
    obtain ⟨y,hy,_,hne⟩ := support_meets hK hz
      ((isClosed_tsupport u).prod (isClosed_tsupport v)).isOpen_compl hn
    exact hy ⟨subset_tsupport u (left_ne_zero_of_mul hne),
      subset_tsupport v (right_ne_zero_of_mul hne)⟩
  · intro φ ψ
    rw [← agreement hf hA]
    obtain ⟨ρ,hρ⟩ := exists_cutoff n
    apply tendsto_nhds_unique (hK ρ hρ _)
    apply (hA ρ hρ _).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    have eq : cutoffKernel (ProperAction.cut w f) ρ ε z = w z * cutoffKernel (left f) ρ ε z := by
      unfold cutoffKernel inverseFourier ProperAction.cut left
      rw [mul_left_comm (w z),← integral_const_mul (w z)]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      ring
    change cutoffKernel (left f) ρ ε z * (ψ z.1 * (φ z.2 * v z.2)) =
      cutoffKernel (ProperAction.cut w f) ρ ε z * (ψ z.1 * φ z.2)
    rw [eq]
    unfold w
    ring

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open BundleCalculus Psi
open private symbolCutoffExists liftSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

variable {M : Manifold} {D T : SmoothBundle M ℂ} (C : Presentation D T)
  (W : Cutoffs C.atlas) {m : ℝ}

def PatchFormula (k : W.I) (χ : E M.dim → ℂ)
    (a : BundleCalculus.Field C.atlas T.rank D.rank) (K : BundleKernel C.src C.dst) :=
  (∀ i j b c φ, K.val i j b c φ ≠ 0 → ∃ z ∈ tsupport φ,
    unchartPair C.atlas i j z ∈ W.block k ×ˢ W.block k) ∧
  ∀ b c φ ψ, kernelAction (diagonalKernel K (W.idx k) b c) φ ψ =
    testPairing (Op (fun z => χ z.2 * (W.outCut k z.1 * a (W.idx k) z b c))
      (Fredholm.cutBy (W.inCut k) (Fredholm.ambientTest φ))) ψ

lemma patchKernels (χ : E M.dim → ℂ) (hc : SymbolCutoff χ)
    {a : BundleCalculus.Field C.atlas T.rank D.rank}
    (ha : BundleCalculus.Symbol C.src C.dst m a) :
    ∃ K : W.I → BundleKernel C.src C.dst, W.Supported K ∧ W.WeightedPrincipal K m a ∧
      ∀ k, ClassicalKernel m (K k) ∧ PatchFormula C W k χ a (K k) := by
  choose L hl using fun k b c => exactChart ((ha.1 (W.idx k)).1 b c)
    ((ha.1 (W.idx k)).2 b c) hc (W.outCut k) (W.inCut k) (W.around k)
  have hm (k : W.I) (b c) : MapsTo (unchartPair C.atlas (W.idx k) (W.idx k))
      (kernelSupport (L k b c)) (W.block k ×ˢ W.block k) := by
    intro z hz
    obtain ⟨hx,hy⟩ := (hl k b c).2.1 hz
    refine ⟨liftSupport _ _ (subset_tsupport (W.inCut k) ?_),liftSupport _ _ hy⟩
    change W.inCut k z.1 ≠ 0
    rw [(W.around k _ hx).self_of_nhds]
    exact one_ne_zero
  choose K he ho hs using fun k => Extension.chartExtension C.src C.dst (W.idx k)
    (W.block k) (W.compact k) (W.block_subset k) (L k)
    (fun b c => (hl k b c).1.1.1) (hm k)
  have sup : W.Supported K := hs
  have cl (k) : ClassicalKernel m (K k) :=
    chartExtensionClassical Change.conjugation sup k (ho k) (by
      rw [he]; exact fun b c => (hl k b c).1)
  refine ⟨K,sup,chartExtensionLaw Change.framePrincipal sup ha cl ?_,?_⟩
  · intro k b c
    rw [he]
    exact ⟨_,(hl k b c).2.2.1,(hl k b c).2.2.2.1⟩
  · intro k
    refine ⟨cl k,hs k,?_⟩
    rw [he]
    exact fun b c => (hl k b c).2.2.2.2

def PatchContinuity : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (C : Presentation D T) (W : Cutoffs C.atlas) (k : W.I)
    {χ : E M.dim → ℂ}, SymbolCutoff χ → ∀ {m : ℝ}
    (a : ℝ → BundleCalculus.Field C.atlas T.rank D.rank)
    (P : ℝ → Action D T),
    (∀ t ∈ Icc (0:ℝ) 1, BundleCalculus.Symbol C.src C.dst m (a t)) →
    (∀ b c, ContDiffOn ℝ ∞ (fun z : ℝ × E M.dim × E M.dim => a z.1 (W.idx k) z.2 b c)
      (Icc 0 1 ×ˢ ((patch C.atlas (W.idx k) : Set _) ×ˢ {ξ | ξ ≠ 0}))) →
    (∀ t ∈ Icc (0:ℝ) 1, ∃ K, ClassicalKernel m K ∧ Psi.Acts C K (P t) ∧
      PatchFormula C W k χ (a t) K) → ContinuousFamily m P

theorem homotopy_of_patch (h : PatchContinuity) : Specs.IndexGeometry.GEO12.Quantize.homotopy := by
  rintro M hM D T m σ ⟨C,a,ha,hd⟩
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨χ,hχ⟩ := symbolCutoffExists M.dim
  have ex (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ P : W.I → Action D T, ∃ K : W.I → BundleKernel C.src C.dst,
        W.Supported K ∧ W.WeightedPrincipal K m (a t) ∧
        ∀ k, ClassicalKernel m (K k) ∧ Psi.Acts C (K k) (P k) ∧
          PatchFormula C W k χ (a t) (K k) := by
    obtain ⟨K,hs,hw,hk⟩ := patchKernels C W χ hχ (ha t ht).1
    choose P hp using fun k => (LocalCalculus.action hM C (hk k).1).exists
    exact ⟨P,K,hs,hw,fun k => ⟨(hk k).1,hp k,(hk k).2⟩⟩
  choose! P hp using ex
  apply assemblePath C W hM ha (fun k t => P t k)
  · intro k
    apply h hM C W k hχ a _ (fun t ht => (ha t ht).1) (hd (W.idx k))
    intro t ht
    obtain ⟨K,_,_,hk⟩ := hp t ht
    exact ⟨K k,hk k⟩
  · intro t ht
    obtain ⟨K,hs,hw,hk⟩ := hp t ht
    exact ⟨K,hs,hw,fun k => ⟨(hk k).1,(hk k).2.1⟩⟩

end IndexGeometry.GEO12.Quantize

namespace IndexGeometry.GEO12.Quantize
open Psi Sobolev.Scale ClosedDuality Fredholm SobolevCore BundleCalculus
open P102.U4 (WholeTests testToSchwartz)
open BundleProductKernel (single action_single)
open LocalCalculus (values pairSection fitsDst)
open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open Filter Topology
variable {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M) (C : Presentation D T)
  {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s m : ℝ}
open private symbolCutoffExists liftSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
open private coord pos norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
variable (W : Cutoffs C.atlas) (k : W.I)

/-- A partition for which only the distinguished chart can meet the kernel block. -/
structure Adapted (Q : Sobolev.Partition T univ) where
  j : Fin Q.count → C.atlas.Index
  p : Fin Q.count
  at_p : j p = W.idx k
  center : ∀ l, Q.center l = C.center (j l)
  η : ∀ l, TestSpace (patch C.atlas (j l))
  eq : ∀ l, (η l : E M.dim → ℂ) = localCut hM Q l
  one : ∀ x, ∑ l, liftCut C.atlas (j l) (η l) x = 1
  away : ∀ l, l ≠ p → ∀ t ∈ tsupport (η l), (C.atlas.chart (j l)).symm t ∉ W.block k

include hM in
lemma adapted_exists : ∃ Q, Nonempty (Adapted hM C W k Q) := by
  classical
  let := hM.1
  let U (i : C.atlas.Index) := C.base ⁻¹' (C.atlas.chart i).source
  have ho (i) : IsOpen (U i) := (C.atlas.chart i).open_source.preimage C.base.continuous
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr (C.atlas.cover (C.base x)))
  let e := Fintype.equivFin (Option S)
  let p := e none
  let j (l) := Option.elim (e.symm l) (W.idx k) Subtype.val
  have ep : j p = W.idx k := by simp [j,p]
  let V (l) := U (j l) ∩ {x | l = p ∨ C.base x ∉ W.block k}
  have ov (l) : IsOpen (V l) := by
    apply (ho _).inter
    by_cases hl : l = p
    · simp [hl]
    · simp only [hl,false_or]
      exact (W.compact k).isClosed.isOpen_compl.preimage C.base.continuous
  have cover : univ ⊆ ⋃ l, V l := by
    intro x hx
    by_cases h : C.base x ∈ W.block k
    · exact mem_iUnion.mpr ⟨p,by exact ⟨by rw [ep]; exact W.block_subset k h,Or.inl rfl⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨r,hr⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨e (some ⟨i,r⟩),by simpa [j] using hr,Or.inr h⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ V ov cover
  have sub (l) : tsupport (ρ l) ⊆ U (j l) := fun _ h => (hρ l h).1
  let Q : Sobolev.Partition T univ := {
    count := Fintype.card (Option S)
    center := fun l => C.center (j l)
    cut := fun l => ρ l
    smooth := fun l => (ρ l).contMDiff.contMDiffOn
    nonneg := fun l x _ => ρ.nonneg l x
    subordinate := fun l x hx =>
      ⟨(C.domain _ x (sub l hx)).1.1,(C.domain _ x (sub l hx)).2⟩
    unity := fun x hx => by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx }
  have ht (l : Fin Q.count) : tsupport (localCut hM Q l) ⊆ patch C.atlas (j l) := by
    let e := bundleChart T hM (Q.center l)
    have hs : tsupport (Q.cut l) ⊆ e.source :=
      fun x hx => (bundleSource T hM _ x).mpr (Q.subordinate l hx)
    have hc := (isClosed_tsupport (Q.cut l)).isCompact.image_of_continuousOn
      (e.continuousOn.mono hs)
    apply Subset.trans (b := e '' tsupport (Q.cut l)) (closure_minimal _ hc.isClosed)
    · rintro _ ⟨x,hx,rfl⟩
      have hu : C.base x ∈ (C.atlas.chart (j l)).source := sub l hx
      have eq : e x = C.atlas.chart (j l) (C.base x) := by
        ext w
        exact (C.coordinates (j l) x hu w).symm
      rw [eq]
      exact (C.atlas.chart (j l)).map_source hu
    · intro y hy
      have ht := (cutSupp hM Q l).2 (subset_tsupport _ hy)
      change e.target.indicator (fun z => (Q.cut l (e.symm z) : ℂ)) y ≠ 0 at hy
      rw [indicator_of_mem ht] at hy
      exact ⟨e.symm y, subset_tsupport _ (Complex.ofReal_ne_zero.mp hy), e.right_inv ht⟩

  let η (l : Fin Q.count) : TestSpace (patch C.atlas (j l)) :=
    ⟨localCut hM Q l,(localCut hM Q l).contDiff,(localCut hM Q l).hasCompactSupport,ht l⟩
  have eq (l : Fin Q.count) : liftCut C.atlas (j l) (η l) =
      fun x => (Q.cut l (C.base.symm x) : ℂ) := by
    funext x
    rw [liftCut]
    by_cases hx : x ∈ (C.atlas.chart (j l)).source
    · rw [indicator_of_mem hx]
      have hb := patchBack hM (LocalCalculus.reversePair C) (j l)
        ((C.atlas.chart (j l)).map_source hx)
      let d := bundleChart T hM (Q.center l)
      change d.target.indicator (fun t => (Q.cut l (d.symm t) : ℂ)) _ = _
      rw [indicator_of_mem (show C.atlas.chart (j l) x ∈ d.target from hb.1)]
      change (Q.cut l ((bundleChart T hM (C.center (j l))).symm _) : ℂ) = _
      rw [show (bundleChart T hM (C.center (j l))).symm _ = C.base.symm x from
        hb.2.trans (congrArg C.base.symm ((C.atlas.chart (j l)).left_inv hx))]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (f := Q.cut l)
        (x := C.base.symm x) (fun h => hx (by simpa [U] using sub l h)),Complex.ofReal_zero]
  refine ⟨Q,⟨⟨j,p,ep,fun _ => rfl,η,fun _ => rfl,?_,?_⟩⟩⟩
  · intro x
    simp_rw [eq]
    rw [← Complex.ofReal_sum,Q.unity _ (mem_univ _),Complex.ofReal_one]
  · intro l hl t h
    have hh := liftSupport _ _ h
    rw [eq] at hh
    intro hn
    revert hh
    change _ ∉ tsupport _
    rw [tsupport,mem_closure_iff_frequently,not_frequently]
    have hnot : C.base.symm ((C.atlas.chart (j l)).symm t) ∉ tsupport (ρ l) :=
      fun h => (hρ l h).2.resolve_left hl (by simpa using hn)
    filter_upwards [C.base.symm.continuous.continuousAt.eventually
      ((isClosed_tsupport (ρ l)).isOpen_compl.eventually_mem hnot)] with y hy
    simp [show Q.cut l (C.base.symm y) = 0 from image_eq_zero_of_notMem_tsupport hy]

def inputCut (f : D.sections) {i : C.atlas.Index} (η : TestSpace (patch C.atlas i))
    (b : Fin D.rank) : TestSpace (patch C.atlas i) :=
  let u := cutSection (smooth_fieldSection hM (E := D) f) (widen hM C η) b
  ⟨u,u.contDiff,u.hasCompactSupport,by
    apply Subset.trans (b := tsupport η) _ η.tsupport_subset
    apply closure_mono
    intro x hx
    exact left_ne_zero_of_mul (show η x * chartValue (fieldSection hM f.val) (C.center i) x b ≠ 0 from hx)⟩

lemma inputCut_sup (f : D.sections) {i : C.atlas.Index} (η : TestSpace (patch C.atlas i))
    (b : Fin D.rank) : tsupport (inputCut hM C f η b) ⊆ tsupport η := by
  apply closure_mono
  intro x hx
  exact left_ne_zero_of_mul (show η x * chartValue (fieldSection hM f.val) (C.center i) x b ≠ 0 from hx)

include hM in
/-- Decompose a smooth input into tests in the source frames, one column at a time. -/
lemma pairingSum {Q : Sobolev.Partition T univ} (R : Adapted hM C W k Q)
    {P : Action D T} {K : BundleKernel C.src C.dst} (hp : Psi.Acts C K P)
    (f : D.sections) (i : C.atlas.Index) (a : Fin T.rank) (ψ : TestSpace (patch C.atlas i)) :
    pairSection C (fitsDst C) i (single a ψ) (P f) =
      ∑ l, ∑ b, K.val i (R.j l) a b (productTest ψ (inputCut hM C f (R.η l) b)) := by
  choose z hz ez using fun l b =>
    LocalCalculus.realizeTest C (R.j l) b (inputCut hM C f (R.η l) b)
  have eq : ∑ l, ∑ b, z l b = f := by
    apply sumInputs C R.j R.η R.one f z hz
    intro l b u hu
    funext c
    rw [← ez l b u hu c]
    by_cases h : c = b
    · subst c
      simp only [single,ite_true,Pi.single_eq_same]
      let t := C.atlas.chart (R.j l) (C.base u)
      change R.η l t * chartValue (fieldSection hM f.val) (C.center (R.j l)) t b = R.η l t * _
      have ht := patchBack hM C (R.j l) ((C.atlas.chart (R.j l)).map_source hu)
      simp only [chartValue,show t ∈ patch (bundleAtlas D hM) (C.center (R.j l)) from ht.1]
      change _ * Sobolev.complexify (D.coord _ ((bundleChart D hM (C.center (R.j l))).symm t)
        (f.val _) b) = _
      rw [show (bundleChart D hM (C.center (R.j l))).symm t = LocalCalculus.backPoint C (R.j l) t from ht.2,
        LocalCalculus.back_chart C (R.j l) hu]
      rfl
    · simp [single,h]
  conv_lhs => rw [← eq]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  rw [← BundleProductKernel.action_single, hp i _ _ (hz l b) _ (ez l b)]
  rfl

lemma productHit {χ : E M.dim → ℂ} {a : BundleCalculus.Field C.atlas T.rank D.rank}
    {K : BundleKernel C.src C.dst} (h : PatchFormula C W k χ a K)
    {i j : C.atlas.Index} {b c} {ψ : TestSpace (patch C.atlas i)} {φ : TestSpace (patch C.atlas j)}
    (hne : K.val i j b c (productTest ψ φ) ≠ 0) :
    (∃ x ∈ tsupport ψ, (C.atlas.chart i).symm x ∈ W.block k) ∧
    (∃ y ∈ tsupport φ, (C.atlas.chart j).symm y ∈ W.block k) := by
  obtain ⟨z,hz,h1,h2⟩ := h.1 _ _ _ _ _ hne
  have hs : tsupport (productTest ψ φ) ⊆ tsupport ψ ×ˢ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z h
    exact ⟨subset_tsupport ψ (left_ne_zero_of_mul h),subset_tsupport φ (right_ne_zero_of_mul h)⟩
  exact ⟨⟨_,(hs hz).1,h1⟩,⟨_,(hs hz).2,h2⟩⟩

variable {χ : E M.dim → ℂ} {Q : Sobolev.Partition T univ}
  (R : Adapted hM C W k Q)

lemma mainCut (R : Adapted hM C W k Q) :
    ∀ x ∈ W.block k, liftCut C.atlas (R.j R.p) (R.η R.p) x = 1 := by
  intro x hx
  have he := R.one x
  rw [Fintype.sum_eq_single R.p] at he
  · exact he
  intro l hl
  rw [liftCut]
  by_cases h : x ∈ (C.atlas.chart (R.j l)).source
  · rw [indicator_of_mem h]
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact R.away l hl _ ht (by rwa [(C.atlas.chart (R.j l)).left_inv h])
  · exact indicator_of_notMem h _

lemma diagonalPair (f : D.sections) (b : Fin T.rank) (c : Fin D.rank)
    (v : WholeTests M.dim ℂ)
    {a : BundleCalculus.Field C.atlas T.rank D.rank}
    {K : BundleKernel C.src C.dst} (hk : PatchFormula C W k χ a K)
    (i : C.atlas.Index) (e : i = W.idx k) (η : TestSpace (patch C.atlas i))
    (h : ∀ x ∈ W.block k, liftCut C.atlas i η x = 1) :
    K.val i i b c (productTest (cutBy η v) (inputCut hM C f η c)) =
      testPairing (Op (fun z => χ z.2 * (W.outCut k z.1 * a (W.idx k) z b c))
        (inputCut hM C f (W.inCut k) c)) v := by
  subst i
  have one (x) (hx : x ∈ tsupport (W.inCut k)) : η x = 1 := by
    have he := h _ (liftSupport _ _ hx)
    have ht := (W.inCut k).tsupport_subset hx
    rwa [liftCut,indicator_of_mem ((C.atlas.chart _).map_target ht),
      (C.atlas.chart _).right_inv ht] at he
  have eq : cutBy (W.inCut k) (ambientTest (inputCut hM C f η c)) =
      inputCut hM C f (W.inCut k) c := by
    ext x
    let t := chartValue (fieldSection hM f.val) (C.center (W.idx k)) x c
    change η x * t * W.inCut k x = W.inCut k x * t
    by_cases hx : x ∈ tsupport (W.inCut k)
    · rw [one x hx,one_mul,mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine (hk.2 b c _ _).trans ?_
  rw [eq]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport (W.outCut k)
  · have hx' : x ∈ tsupport (W.inCut k) := subset_tsupport _ (by
      change W.inCut k x ≠ 0
      rw [(W.around k x hx).self_of_nhds]; exact one_ne_zero)
    change _ * (v x * η x) = _ * v x
    rw [one x hx',mul_one]
  · simp [Op,inverseFourier,image_eq_zero_of_notMem_tsupport hx]

lemma patchPair (R : Adapted hM C W k Q) (f : D.sections) (b : Fin T.rank)
    (v : WholeTests M.dim ℂ) (l : Fin Q.count)
    {a : BundleCalculus.Field C.atlas T.rank D.rank} {P : Action D T}
    {K : BundleKernel C.src C.dst} (hp : Psi.Acts C K P) (hk : PatchFormula C W k χ a K) :
    pairSection C (fitsDst C) (R.j l) (single b (cutBy (R.η l) v)) (P f) =
      if l = R.p then ∑ c, testPairing
        (Op (fun z => χ z.2 * (W.outCut k z.1 * a (W.idx k) z b c))
          (inputCut hM C f (W.inCut k) c)) v else 0 := by
  rw [pairingSum hM C W k R hp,Fintype.sum_eq_single R.p]
  · split
    · next e =>
        subst l
        exact Finset.sum_congr rfl fun c _ =>
          diagonalPair hM C W k f b c v hk _ R.at_p _ (mainCut hM C W k R)
    · next e =>
        apply Finset.sum_eq_zero
        intro c _
        by_contra hn
        obtain ⟨x,hx,hb⟩ := (productHit C W k hk hn).1
        apply R.away l e x _ hb
        exact (show tsupport (cutBy (R.η l) v) ⊆ tsupport (R.η l) from
          closure_mono fun y hy => right_ne_zero_of_mul
            (show v y * R.η l y ≠ 0 from hy)) hx
  · intro j hj
    apply Finset.sum_eq_zero
    intro c _
    by_contra hn
    obtain ⟨x,hx,hb⟩ := (productHit C W k hk hn).2
    exact R.away j hj x (inputCut_sup hM C _ _ _ hx) hb
open KernelLimit AmplitudeReduction
/-- Localize the ambient output test before subtracting the distribution kernels. -/
lemma subtractPair {n : ℕ} {U : TopologicalSpace.Opens (E n)}
    {a b : Sym n} (ha : IsSymbol U m a) (hb : IsSymbol U m b)
    (u : TestSpace U) (h : ∀ x ∉ tsupport u, ∀ ξ, a (x,ξ) = 0 ∧ b (x,ξ) = 0)
    (φ : TestSpace U) (v : WholeTests n ℂ) :
    testPairing (Op (a-b) φ) v = testPairing (Op a φ) v - testPairing (Op b φ) v := by
  have eq (p : Sym n) (hp : ∀ x ∉ tsupport u, ∀ ξ, p (x,ξ) = 0) :
      testPairing (Op p φ) v = testPairing (Op p φ) (cutBy (larger u) v) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport u
    · change _ * v x = _ * (v x * larger u x)
      rw [larger_eq _ _ hx,mul_one]
    · simp [Op,inverseFourier,hp x hx]
  obtain ⟨L,hL,_⟩ := distributionLimit (leftAmplitude ha)
  obtain ⟨K,hK,_⟩ := distributionLimit (leftAmplitude hb)
  have hl : IsAmplitudeKernel (left (a-b)) (L-K) :=
    kernel_sub (leftAmplitude ha) (leftAmplitude hb) hL hK
  rw [eq a (fun x hx ξ => (h x hx ξ).1),eq b (fun x hx ξ => (h x hx ξ).2),
    eq (a-b) (by intro x hx ξ; simp [(h x hx ξ).1,(h x hx ξ).2]),
    ← agreement ha hL,← agreement hb hK,
    ← agreement (ProperCalculus.symbol_sub ha hb le_rfl le_rfl) hl]
  rfl

/-- Transfer the Schur estimate to Fourier coordinates, keeping the normalization on both sides. -/
lemma chartHilbert {n : ℕ} {U : TopologicalSpace.Opens (E n)}
    (u : TestSpace U) {χ : E n → ℂ} (hc : SymbolCutoff χ)
    {a : ℝ → Sym n}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E n × E n => a z.1 z.2)
      (Icc 0 1 ×ˢ ((U : Set _) ×ˢ {ξ | ξ ≠ 0})))
    (hom : ∀ t ∈ Icc (0:ℝ) 1, HomogeneousOn U m (a t))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ContDiffOn ℝ ∞ (a t) ((U : Set _) ×ˢ {ξ | ξ ≠ 0}))
    (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1,
      ∀ φ : TestSpace U, ∃ g : Hilbert n,
        ‖factor n • g‖ ≤ B * dist t r * ‖factor n • J s (testToSchwartz n ℂ (ambientTest φ))‖ ∧
        ∀ v : WholeTests n ℂ, synth (s-m) g (testToSchwartz n ℂ v) =
          testPairing (Op (chartPath u χ a t) φ) v - testPairing (Op (chartPath u χ a r) φ) v := by
  obtain ⟨B,hB,h⟩ := chartPathSchur u hc ha hom s
  refine ⟨B,hB,?_⟩
  intro t ht r hr φ
  obtain ⟨L,hl,he⟩ := h t ht r hr
  let p := testToSchwartz n ℂ (ambientTest φ)
  let w := coord s (factor n • J s p)
  have hw : ∀ v, w.val v = testPairing (ambientTest φ) v := by
    intro v
    change synth s ((factor n)⁻¹ • factor n • J s p) v = _
    rw [inv_smul_smul₀ (pos n).ne',CoordinateSobolev.synthJ]
    rfl
  have hs (z) (hz : z ∈ Icc (0:ℝ) 1) : IsSymbol U m (chartPath u χ a z) := by
    have pr : PrincipalHomogeneous U m (chartPath u χ a z) (fun y => u y.1 * a z y) :=
      homogeneousCut (by
        intro x hx ξ hn r hr
        simp only [hom z hz x hx ξ hn r hr,mul_smul_comm,Function.comp_apply])
        ((u.contDiff.comp contDiff_fst).contDiffOn.mul (hd z hz)) hc
    obtain ⟨_,_,hb,_⟩ := pr
    exact hb.1
  refine ⟨(factor n)⁻¹ • (coord (s-m)).symm (L w),?_,?_⟩
  · rw [smul_inv_smul₀ (pos n).ne']
    simpa only [norm_eq,w,Equiv.symm_apply_apply] using hl w
  · intro v
    rw [← subtractPair (hs t ht) (hs r hr) u (by
      intro x hx ξ; simp [chartPath,image_eq_zero_of_notMem_tsupport hx])]
    change (coord (s-m) ((coord (s-m)).symm (L w))).val _ = _
    rw [Equiv.apply_symm_apply]
    exact he (ambientTest φ) w hw _

variable (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d Q (s-m))

include hM in
lemma inputBound {i : C.atlas.Index} (η : TestSpace (patch C.atlas i)) (b : Fin D.rank) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : D.sections) (x : X.V), Regular ν f.val (X.e.symm x).val →
      ‖factor M.dim • J s (testToSchwartz M.dim ℂ (ambientTest (inputCut hM C f η b)))‖ ≤
        R * ‖mc hM A X x‖ := by
  let : CompactSpace (bundleAtlas D hM).Base := hM.1
  let θ := widen hM C η
  let F : Ambient (localization hM A) D.rank →L[ℝ] Hilbert M.dim := {
    toFun := reconstruct (localization hM A) s (frames D hM) b θ
    map_add' := by
      intro x y
      simp [ClosedDuality.reconstruct,smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp [ClosedDuality.reconstruct,Finset.smul_sum,smul_comm (factor M.dim)⁻¹ c]
    cont := reconstruct_cont _ _ _ _ _ }
  refine ⟨‖factor M.dim‖ * ‖F‖,by positivity,?_⟩
  intro f x hx
  have eq : F (mc hM A X x) =
      J s (testToSchwartz M.dim ℂ (ambientTest (inputCut hM C f η b))) := by
    change reconstruct (localization hM A) s (frames D hM) b θ (mc hM A X x) = _
    unfold mc
    erw [reconstruct_coords (Sobolev.Scale.localization hM A) (chartMember hM A s (X.e.symm x)) b θ]
    apply raw_regular (regular_repr hM A ν _ f hx)
    · intro t
      change θ t * chartValue (fieldSection hM f.val) _ t b = _
      simp [chartValue,t.property]
    · intro t ht
      change θ t * chartValue (fieldSection hM f.val) _ t b = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (θ.tsupport_subset h)),zero_mul]
  rw [← eq,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)

lemma readPiece (R : Adapted hM C W k Q) (f : T.sections) (y : Y.V)
    (hy : Regular ν f.val (Y.e.symm y).val) (l : Fin Q.count) (b : Fin T.rank)
    (g : Hilbert M.dim)
    (hg : ∀ v : WholeTests M.dim ℂ,
      synth (s-m) g (testToSchwartz M.dim ℂ v) =
        pairSection C (fitsDst C) (R.j l) (single b (cutBy (R.η l) v)) f) :
    mc hM Q Y y (l,b) = factor M.dim • g := by
  have hs := (R.η l).tsupport_subset
  rw [R.eq] at hs
  apply outputPiece hM C ν Y f y hy _ l b (R.center l) hs
  intro v
  rw [hg]
  congr 3
  ext x
  change v x * R.η l x = v x * localCut hM Q l x
  rw [R.eq]

/-- A uniform Lipschitz estimate for one output row, valid for every partition component. -/
lemma rowBound (R : Adapted hM C W k Q) (hc : SymbolCutoff χ)
    (a : ℝ → BundleCalculus.Field C.atlas T.rank D.rank)
    (P : ℝ → Action D T)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, BundleCalculus.Symbol C.src C.dst m (a t))
    (hd : ∀ b c, ContDiffOn ℝ ∞ (fun z : ℝ × E M.dim × E M.dim => a z.1 (W.idx k) z.2 b c)
      (Icc 0 1 ×ˢ ((patch C.atlas (W.idx k) : Set _) ×ˢ {ξ | ξ ≠ 0})))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∃ K, ClassicalKernel m K ∧ Psi.Acts C K (P t) ∧
      PatchFormula C W k χ (a t) K) (b : Fin T.rank) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1,
      ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val →
      Regular ν ((P t - P r) f).val (Y.e.symm y).val →
      ∀ l : Fin Q.count, ‖mc hM Q Y y (l,b)‖ ≤ L * dist t r * ‖mc hM A X x‖ := by
  choose U hu hU using fun c => inputBound hM C ν X (W.inCut k) c
  choose V hv hV using fun c => chartHilbert (W.outCut k) hc
    (a := fun t z => a t (W.idx k) z b c) (m := m) (hd b c)
    (fun t ht => ((ha t ht).1 _).1 b c) (fun t ht => ((ha t ht).1 _).2 b c) s
  let L := ∑ c, V c * U c
  have hl : 0 ≤ L := Finset.sum_nonneg fun c _ => mul_nonneg (hv c) (hu c)
  refine ⟨L,hl,?_⟩
  intro t ht r hr f x y hx hy l
  obtain ⟨K,_,hk,hk'⟩ := hp t ht
  obtain ⟨H,_,hh,hh'⟩ := hp r hr
  choose g hg eg using fun c => hV c t ht r hr (inputCut hM C f (W.inCut k) c)
  have eq : mc hM Q Y y (l,b) = factor M.dim • (if l = R.p then ∑ c, g c else 0) := by
    apply readPiece hM C ν W k Y R _ y hy
    intro v
    rw [LinearMap.sub_apply,map_sub,patchPair hM C W k R f b v l hk hk',
      patchPair hM C W k R f b v l hh hh']
    split
    · rw [synth_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => eg c v
    · simpa using synth_sum (fun _ : Fin 0 => (0 : Hilbert M.dim)) (s-m)
        (testToSchwartz M.dim ℂ v)
  rw [eq]
  split
  · rw [Finset.smul_sum]
    apply (norm_sum_le _ _).trans
    unfold L
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    apply (hg c).trans
    apply (mul_le_mul_of_nonneg_left (hU c f x hx) (mul_nonneg (hv c) dist_nonneg)).trans
    exact le_of_eq (by ring)
  · rw [smul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hl dist_nonneg) (norm_nonneg _)

theorem patchContinuity : PatchContinuity := by
  intro M hM D T C W k χ hc m a P ha hd hp d ν A B s X Y
  obtain ⟨Q,⟨R⟩⟩ := adapted_exists hM C W k
  obtain ⟨Z⟩ := model_exists (d := d) hM Q (s-m)
  obtain ⟨F,hF⟩ := changePartition hM Z Y
  suffices ∃ L : ℝ → X.V →L[ℂ] Z.V, ContinuousOn L (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ExtendsAction ν X Z (P t) (L t) by
    obtain ⟨L,hl,he⟩ := this
    refine ⟨fun t => F.comp (L t),continuousOn_const.clm_comp hl,?_⟩
    intro t ht f x hx
    rw [ContinuousLinearMap.comp_apply,hF]
    exact he t ht f x hx
  choose U hu hU using rowBound hM C ν W k X Z R hc a P ha hd hp
  let V (i : Fin Q.count × Fin T.rank) := U i.2
  let L := Real.sqrt (∑ i, V i ^ 2)
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  have h (t) (ht : t ∈ Icc (0:ℝ) 1) : ∃ G, ExtendsAction ν X Z (P t) G := by
    obtain ⟨K,hk,he,_⟩ := hp t ht
    exact mapping hM (m := m) ⟨C,K,he,hk⟩ ν X Z
  apply extendPath hM ν X Z P h hl
  intro t ht r hr f x y hx hy
  have hh : ‖mc hM Q Z y‖ ≤ L * (dist t r * ‖mc hM A X x‖) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl (mul_nonneg dist_nonneg (norm_nonneg _))),
      PiLp.norm_sq_eq_of_L2, mul_pow, show L ^ 2 = ∑ i, V i ^ 2 from
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow,← mul_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) (hU i.2 t ht r hr f x y hx hy i.1) 2
  rw [mc_norm,mc_norm,← mul_assoc L,mul_left_comm (L * dist t r)] at hh
  exact (mul_le_mul_iff_right₀ (factor_pos M.dim)).mp hh

theorem homotopy : Specs.IndexGeometry.GEO12.Quantize.homotopy :=
  homotopy_of_patch patchContinuity

end IndexGeometry.GEO12.Quantize
