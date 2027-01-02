import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DefectSign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TerminalEntropy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A02
import Mathlib.Analysis.Matrix.Order
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DefectSign
open RicciFlow Geometry KernelCompact KernelDuality MetricVariation Transport.Native
open TerminalEntropy
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b t : ℝ}
  {J : Set ℝ} {u h ht : ℝ → M → ℝ}
set_option maxHeartbeats 1600000

lemma square_nonneg (G : RiemannianMetric M) (S : Two M) (x : M) : 0 ≤ pair G S S x := by
  have P := (gramPositive G x (basis x)).inv.posSemidef
  have H := (P.kronecker P).dotProduct_mulVec_nonneg
    (fun i => S x (basis x i.1) (basis x i.2))
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, star_trivial,
    Matrix.kroneckerMap_apply, Finset.mul_sum] at H
  unfold pair traceMetric
  simp only [Finset.mul_sum]
  refine le_trans H (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

open Support.SpatialTimeDerivative
open private chartSmooth pull domain timeRate uniqueDomain from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

lemma jointTime (hj : Convex ℝ J) (hn : J.Nontrivial) (hh : Joint J h)
    (hd : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht r x) J r) :
    Joint J ht := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  let e := extChartAt M.model z
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (s,z) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,z) contMDiffAt_snd)
  have hf := (chartSmooth isOpen_univ hh hs hz (mem_extChartAt_source z)).fderivWithin_right
    (m := ∞) (uniqueDomain M hj hn) (by simp) ⟨hs,mem_range_self _⟩
  have hc := hf.contMDiffWithinAt.comp (s,z) (hq.contMDiffWithinAt (s := J ×ˢ univ))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  have v : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun _ : ℝ × M => ((1:ℝ),(0:Model M))) (J ×ˢ univ) (s,z) := contMDiffWithinAt_const
  have eq (r : ℝ) (hr : r ∈ J) (y : M) (hy : y ∈ e.source) :
      ht r y = fderivWithin ℝ (pull h z) (domain M J) (r,e y) (1,0) := by
    have H := timeRate (mem_range_self (f := M.model) (chartAt _ z y))
      ((chartSmooth isOpen_univ hh hr (mem_univ y) hy).differentiableWithinAt
        (by simp)).hasFDerivWithinAt
    refine UniqueDiffWithinAt.eq_deriv J (uniqueDiffOn_convex hj (hj.nontrivial_iff_nonempty_interior.mp hn) r hr) (hd r hr y) ?_
    exact H.congr (fun _ _ => by change _ = h _ (e.symm (e y)); rw [e.left_inv hy])
      (by change _ = h _ (e.symm (e y)); rw [e.left_inv hy])
  apply (hc.clm_apply v).congr_of_eventuallyEq _ (eq s hs z (mem_extChartAt_source z))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := M.model) z).mem_nhds (mem_extChartAt_source z)))] with p hp he'
  exact eq p.1 hp.1 p.2 he'

lemma mono_of_rate {F R : ℝ → ℝ} (hj : Convex ℝ J)
    (hd : ∀ t ∈ J, HasDerivWithinAt F (R t) J t)
    (hp : ∀ t ∈ J, 0 ≤ R t) : MonotoneOn F J :=
  monotoneOn_of_hasDerivWithinAt_nonneg hj (fun s hs => (hd s hs).continuousWithinAt)
    (f' := R) (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs => hp s (interior_subset hs))

lemma testedMono (hc : Closed M) (V : ∀ t, Volume (g t)) (hab : a < b)
    (hg : IsFlow g (Ico a b)) (hh : Forward g a b h)
    (hu : Joint (Ico a b) u)
    (hd : ∀ r ∈ Ico a b, ∀ x, HasDerivWithinAt (fun s => u s x) (ht r x) (Ico a b) r)
    (hp : ∀ r ∈ Ico a b, ∀ x, -laplacian (g r) (u r) x + scalar (g r) x * u r x ≤ ht r x) :
    MonotoneOn (fun s => test V u (h s) s) (Ico a b) := by
  let J := Ico a b
  have hj : Joint J h := hh.1.mono (prod_mono Ico_subset_Icc_self Subset.rfl)
  let R := fun s x => laplacian (g s) (h s) x * u s x +
    h s x * (ht s x - scalar (g s) x * u s x)
  have deriv (t) (htj : t ∈ J) : HasDerivWithinAt (fun s => test V u (h s) s)
      (∫ x, R t x ∂(V t).measure.μ) J t := by
    obtain ⟨hv,hn,_,K,hk,hvK,hs,hm⟩ := window hab (.inr rfl) htj
    let w := fun s x => h s x * u s x * ratio (g s) (g t) x
    have hr := ratioJoint V hg.1 t
    have hw : Joint J w := (hj.mul hu).mul hr
    have dw (r) (hjr : r ∈ J) (x) : HasDerivWithinAt (fun s => w s x)
        (R r x * ratio (g r) (g t) x) J r := by
      have dr := (volumeFlow (x := x) hg hjr (Pi.basisFun ℝ (Fin M.dim))).div_const
        (volumeDensity (g t) x (Pi.basisFun ℝ (Fin M.dim)))
      have dh := (hh.2.1 r (Ico_subset_Icc_self hjr) x).mono Ico_subset_Icc_self
      convert (dh.mul (hd r hjr x)).mul dr using 1
      · rfl
      simp only [R,ratio,Pi.mul_apply]
      ring
    have H := diffIntegral hc (V t) hv hn hw dw htj hk hvK hs hm
    have e (s) (hs : s ∈ J) : test V u (h s) s = ∫ x, w s x ∂(V t).measure.μ :=
      changeVolume hc (V s) (V t) ((cont (slice hj hs)).fun_mul (cont (slice hu hs)))
        (cont (slice hr hs))
    have er (x : M) : ratio (g t) (g t) x = 1 := by
      have p := (V t).density.positive x (Pi.basisFun ℝ (Fin M.dim))
      rw [(V t).metric] at p
      exact div_self p.ne'
    simp only [er,mul_one] at H
    exact H.congr e (e t htj)
  apply mono_of_rate (convex_Ico _ _) deriv
  intro t htj
  have sh := slice hj htj
  have su := slice hu htj
  have hn := (window hab (.inr rfl) htj).2.1
  have st := slice (jointTime (convex_Ico _ _) hn hu hd) htj
  have A := cint hc (V t) ((cont (lapSmooth (g t) sh)).fun_mul (cont su))
  have B := cint hc (V t) ((cont sh).fun_mul (cont (lapSmooth (g t) su)))
  have C : Integrable (R t) (V t).measure.μ := A.add (cint hc (V t)
    ((cont sh).fun_mul ((cont st).sub ((cont (HeatIdentity.scSm (g t))).fun_mul (cont su)))))
  refine le_trans (b := ∫ x, laplacian (g t) (h t) x * u t x -
    h t x * laplacian (g t) (u t) x ∂(V t).measure.μ) ?_ (integral_mono (A.sub B) C ?_)
  · rw [integral_sub A B,exchange hc (V t) sh su,sub_self]
  intro x
  simp only [R]
  linarith [mul_le_mul_of_nonneg_left (hp t htj x) (hh.2.2 t (Ico_subset_Icc_self htj) x)]

open HeatIdentity in
lemma entropyAlgebra (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    {r : ℝ} (hr : 0 < r) {f k v : M → ℝ} (hf : Sm f) (hk : Sm k) (hv : Sm v)
    (he : v = density r f) :
    (∫ x, k x * defect G r f x ∂V.measure.μ) +
      r * (∫ x, (laplacian G k x * f x + k x * rate G r f x -
        laplacian G (fun y => k y * f y) x) * v x ∂V.measure.μ) =
    (∫ x, k x * f x * v x ∂V.measure.μ) - (M.dim : ℝ)/2 * (∫ x, k x * v x ∂V.measure.μ) -
      2*r * (∫ x, laplacian G k x * v x ∂V.measure.μ) := by
  have cr : Sm (rate G r f) :=
    (((smC _).add (sqSm G hf)).sub (scSm G)).sub (lapSm G hf)
  have A : Integrable (fun x => k x * defect G r f x) V.measure.μ := by
    rw [he] at hv
    exact cint hc V (cont (hk.mul ((smB G hf r).mul hv)))
  have B := cint hc V (cont (((((lapSm G hk).mul hf).add (hk.mul cr)).sub
    (lapSm G (f := fun y => k y * f y) (hk.mul hf))).mul hv))
  have C := cint hc V (cont ((hk.mul hf).mul hv))
  have D := cint hc V (cont (hk.mul hv))
  have E : Integrable (fun x => G.g x (gradient G v x) (gradient G k x)) V.measure.μ := by
    simp only [gradPair]
    exact cint hc V (cont (directional_smooth isOpen_univ hv (gradSm G hk)))
  have eq : (∫ x, laplacian G k x * v x ∂V.measure.μ) =
      -(∫ x, G.g x (gradient G v x) (gradient G k x) ∂V.measure.μ) := by
    simp_rw [mul_comm (laplacian G k _) (v _)]
    exact green hc V hv hk
  erw [eq,mul_neg,sub_neg_eq_add,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add A (B.const_mul _),← integral_sub C (D.const_mul _),
    ← integral_add (C.sub (D.const_mul _)) (E.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  rw [lapMul G x hk hf,gradPair,he,dDen x hf,← dual G x f,G.symm x (gradient G k x),
    dual G x k]
  unfold defect rate
  field_simp
  ring

lemma terminalArgument {D F L R : ℝ → ℝ} (hab : a < b)
    (hm : MonotoneOn D (Ico a b)) (hF : Tendsto F (𝓝[<] b) (𝓝 0))
    (hL : Tendsto (fun t => 2*(b-t)*L t) (𝓝[<] b) (𝓝 0))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt F (R t) (Ico a b) t)
    (he : ∀ t ∈ Ico a b, D t + (b-t)*R t = F t - 2*(b-t)*L t) : D a ≤ 0 := by
  by_contra! hp
  let c := D a / 2
  have hc : 0 < c := half_pos hp
  have ev : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b ∧ F t < c ∧ -c < 2*(b-t)*L t :=
    Eventually.and (Ico_mem_nhdsLT hab : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b)
      ((hF.eventually (gt_mem_nhds hc)).and (hL.eventually (lt_mem_nhds (neg_lt_zero.mpr hc))))
  obtain ⟨s,hs,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ev
  let W := fun t => (b-t)*(c-F t)
  have hw : MonotoneOn W (Ioo s b) := by
    have sub : Ioo s b ⊆ Ico a b := fun _ h => (hsub h).1
    apply mono_of_rate (convex_Ioo _ _) (R := fun t => -1*(c-F t)+(b-t)*(-R t))
    · intro t ht
      simpa using! ((hasDerivWithinAt_id t (Ioo s b)).const_sub b).mul
        (((hd t (sub ht)).mono sub).const_sub c)
    intro t ht
    have e := hm (left_mem_Ico.mpr hab) (sub ht) (sub ht).1
    have q := (hsub ht).2.2
    dsimp [c] at *
    linarith [he t (sub ht)]
  have lim : Tendsto W (𝓝[<] b) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).sub
      (show Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds)).mul
      ((tendsto_const_nhds (x := c)).sub hF)
  obtain ⟨t,hst,htb⟩ := exists_between (show s < b from hs)
  have p : 0 < W t := mul_pos (sub_pos.mpr htb) (sub_pos.mpr (hsub ⟨hst,htb⟩).2.1)
  apply p.not_ge
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT htb] with y hy using hw ⟨hst,htb⟩ ⟨hst.trans hy.1,hy.2⟩ hy.1.le

variable {V : ∀ t, Volume (g t)} {q : M}

lemma lapError (hc : Closed M) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hu : Kernel V a b q u) (hh : Forward g a b h) :
    Tendsto (fun t => 2*(b-t)*test V u (laplacian (g t) (h t)) t) (𝓝[<] b) (𝓝 0) := by
  let := hc.1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (lapJoint (convex_Icc _ _) hg.1 (h := h) hh.1).continuousOn
  apply squeeze_zero_norm' (a := fun t => ‖2*(b-t)‖*C)
  · filter_upwards [Ico_mem_nhdsLT hab] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (test_bound (hu.2.1 t ht).1 (hu.2.1 t ht).2
      (fun x => hC (t,x) ⟨Ico_subset_Icc_self ht,trivial⟩)) (norm_nonneg _)
  · simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := b)).sub
      (show Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds))).norm.mul_const C)

def pot (b : ℝ) (u : ℝ → M → ℝ) (s : ℝ) := potential (b-s) (u s)

lemma potLimit (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hu : Kernel V a b q u) (hh : Forward g a b h)
    (hf : Joint (Ico a b) (pot b u)) :
    Tendsto (fun t => test V u (fun x => h t x * pot b u t x) t - M.dim / (2:ℝ) * h b q)
      (𝓝[<] b) (𝓝 0) := by
  have htau : Tendsto (fun t => b-t) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := b)).sub
        (show Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < b from ht)
  have H := ((TerminalEntropy.limit hc hm g a b hab hg V q u hu h hh).comp htau).neg
  rw [neg_zero] at H
  refine H.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hab] with t ht
  have eq := TerminalEntropy.pairing hc hm g a b hab hg V q u hu h hh t ht
  let c := M.dim / (2:ℝ) * Real.log (4*Real.pi*(b-t))
  have A := cint hc (V t) ((cont (slice (h := h) hh.1 (Ico_subset_Icc_self ht))).fun_mul
    (cont (slice hu.1.1 ht)))
  have B := cint hc (V t) (((cont (slice (h := h) hh.1 (Ico_subset_Icc_self ht))).fun_mul
    (cont (slice hf ht))).fun_mul (cont (slice hu.1.1 ht)))
  have e (x : M) : h t x * u t x * Real.log (u t x) =
      -(h t x * pot b u t x * u t x) - c * (h t x * u t x) := by
    unfold pot potential c
    ring
  simp only [Function.comp_apply,weighted,test]
  rw [sub_sub_cancel]
  simp_rw [e]
  erw [integral_sub B.neg (A.const_mul c),integral_neg,integral_const_mul]
  unfold test at eq
  rw [eq]
  unfold c
  ring

lemma denEq (hr : 0 < b-t) (hp : ∀ x, 0 < u t x) :
    density (b-t) (pot b u t) = u t := by
  funext x
  unfold density pot potential
  rw [Real.rpow_def_of_pos (by positivity),← Real.exp_add,← Real.exp_log (hp x)]
  simp only [Real.log_exp]
  congr 1
  ring

lemma restrictFlow (hg : IsFlow g J) {I : Set ℝ} (hs : I ⊆ J) : IsFlow g I :=
  ⟨fun U ho X Y hx hy => (hg.1 U ho X Y hx hy).mono (prod_mono hs (Subset.refl _)),
    fun r hr x v w => (hg.2 r (hs hr) x v w).mono hs⟩

def D (g : ℝ → RiemannianMetric M) (b : ℝ) (u : ℝ → M → ℝ) (s : ℝ) :=
  defect (g s) (b-s) (pot b u s)

open HeatIdentity in
lemma tested (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hu : Kernel V a b q u) (hh : Forward g a b h) :
    test V (D g b u) (h a) a ≤ 0 ∧ Sm (D g b u a) := by
  let J := Ico a b
  have ha : a ∈ J := left_mem_Ico.mpr hab
  have hj : Convex ℝ J := convex_Ico a b
  have hn := (window hab (.inr rfl) ha).2.1
  have hg' := restrictFlow hg Ico_subset_Icc_self
  have hp : ∀ s ∈ J, 0 < b-s := fun s hs => sub_pos.mpr hs.2
  have hd : ∀ s ∈ J, HasDerivWithinAt (fun t => b-t) (-1) J s :=
    fun s _ => (hasDerivWithinAt_id s J).const_sub b
  obtain ⟨v,_,hv,uniq,_⟩ := (existsUnique hc hm g a b hab hg).2 V q
  have eq (s) (hs : s ∈ J) : density (b-s) (pot b u s) = u s :=
    denEq (hp s hs) (by rw [uniq u hu hs]; exact (hv s hs).2.1)
  have H : ConjugateHeat g J (fun s => density (b-s) (pot b u s)) := by
    refine ⟨hu.1.1.congr (fun p h => congrFun (eq p.1 h.1) p.2),?_⟩
    intro t ht x
    dsimp only
    rw [eq t ht]
    exact (hu.1.2 t ht x).congr (fun s hs => congrFun (eq s hs) x) (congrFun (eq t ht) x)
  have hf := jointF (F := pot b u) hj hn ha hp hd H.1
  let R := fun s => rate (g s) (b-s) (pot b u s)
  have dr : ∀ t ∈ J, ∀ x, HasDerivWithinAt (fun s => pot b u s x) (R t x) J t :=
    fun t ht x => fRate x ht hp (hd t ht) H (KernelDuality.slice hf ht)
  have jr := jointTime hj hn hf dr
  have jl := lapJoint hj hg'.1 hf
  have jt : KernelDuality.Joint J (fun s _ => b-s : ℝ → M → ℝ) :=
    contMDiffOn_const.sub contMDiffOn_fst
  have jd : KernelDuality.Joint J (D g b u) := by
    apply ((((jt.mul (jl.sub jr)).add hf).sub
      (fixed (smC (M := M) ((M.dim : ℝ)/2)) (J := J))).mul hu.1.1).congr
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change defect (g s) (b-s) (pot b u s) x =
      ((b-s)*(laplacian (g s) (pot b u s) x - R s x) + pot b u s x - M.dim / (2:ℝ))*u s x
    unfold defect R rate
    rw [eq s hs]
    have := hp s hs
    field_simp
    ring
  refine ⟨?_,KernelDuality.slice jd ha⟩
  have mono : MonotoneOn (fun s => test V (D g b u) (h s) s) J := by
    apply testedMono (u := D g b u) hc V hab hg' hh jd (localConjugateHeat M g J hj hg' _ _ hp hd H)
    intro s hs x
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp s hs).le)
      (square_nonneg _ _ _)) (pos x _ (hp s hs)).le)
  let K := fun s x => h s x * pot b u s x
  let T := fun s x => laplacian (g s) (h s) x * pot b u s x + h s x * R s x
  have jh : KernelDuality.Joint J h := hh.1.mono (prod_mono Ico_subset_Icc_self Subset.rfl)
  have jk : KernelDuality.Joint J K := jh.mul hf
  have dk : ∀ t ∈ J, ∀ x, HasDerivWithinAt (fun s => K s x) (T t x) J t :=
    fun t ht x => ((hh.2.1 t (Ico_subset_Icc_self ht) x).mono Ico_subset_Icc_self).mul (dr t ht x)
  refine terminalArgument (D := fun s => test V (D g b u) (h s) s) hab mono (potLimit hc hm hab hg hu hh hf) (lapError hc hab hg hu hh)
    (R := fun t => test V u (T t - laplacian (g t) (K t)) t)
    (fun t ht => (evolving hc V hab hg (.inr rfl) hu.1 jk dk ht).sub_const _) ?_
  intro t ht
  rw [← TerminalEntropy.pairing hc hm g a b hab hg V q u hu h hh t ht]
  exact entropyAlgebra (f := pot b u t) (k := h t) (v := u t) hc (V t) (hp t ht) (KernelDuality.slice hf ht) (KernelDuality.slice jh ht)
    (KernelDuality.slice hu.1.1 ht) (eq t ht).symm

open private KernelUniqueness.pairing KernelUniqueness.restrict_kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelUniqueness

lemma initialTest (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b)
    (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u)
    (k : M → ℝ) (hk : ScalarOn M univ k) (hp : ∀ x, 0 ≤ k x) :
    test V (D g b u) k a ≤ 0 ∧ ScalarOn M univ (D g b u a) := by
  obtain ⟨h,hh,hi,hd⟩ := (KernelCauchy.result_theorem hc hm g a b hab hg V q k hk).2
  have hn (t) (ht : t ∈ Icc a b) (x : M) : 0 ≤ h t x := by
    rcases ht.1.eq_or_lt with he|he
    · rw [← he,hi]; exact hp x
    have sub : Icc a t ⊆ Icc a b := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
    have hg' := restrictFlow hg sub
    obtain ⟨w,hw,_⟩ := (existsUnique hc hm g a t he hg').2 V x
    rw [← KernelUniqueness.pairing hc hm he hg' hw
      (h := h) (hh.mono (prod_mono sub Subset.rfl)) (fun s hs y => (hd s (sub hs) y).mono sub)]
    exact integral_nonneg fun y => mul_nonneg (by rw [hi]; exact hp y)
      ((hw.2.1 a (left_mem_Ico.mpr he)).1 y)
  have H := tested hc hm hab hg hu (h := h) ⟨hh,hd,hn⟩
  rwa [show h a = k from funext hi] at H

theorem sign : signType := by
  intro M hc hm g a b hab hg V q u hu t ht x
  have all := initialTest hc hm ht.2 (restrictFlow hg (Icc_subset_Icc_left ht.1))
    (KernelUniqueness.restrict_kernel hu ht.1)
  have hs := (all (fun _ => 0) contMDiffOn_const (fun _ => le_rfl)).2
  change D g b u t x ≤ 0
  by_contra! hpos
  obtain ⟨k,_,hk⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    ((cont hs).continuousAt.preimage_mem_nhds (lt_mem_nhds hpos))
  have H := (all k k.contMDiff.contMDiffOn (fun _ => k.nonneg)).1
  apply H.not_gt
  have cf := k.continuous.fun_mul (cont hs)
  apply (integral_pos_iff_support_of_nonneg _ (cint hc (V t) cf)).mpr
  · exact KernelData.positive hc (V t) _ cf.isOpen_support
      ⟨x,mul_ne_zero (by simp) hpos.ne'⟩
  intro y
  by_cases hy : k y = 0
  · simp [hy]
  exact mul_nonneg k.nonneg (le_of_lt (hk (subset_tsupport k hy)))

end IndexGeometry.GEO12.DefectSign
