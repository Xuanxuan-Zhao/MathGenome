import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeTruncatedTesting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGraphApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeScalarSmooth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace IndexGeometry.GEO12.YamabeTruncatedTesting
open Sobolev Geometry YamabeRegular YamabeSmoothSobolev YamabeGraphApproximation
  YamabeScalarSmooth YamabeMetricCalculus
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
set_option maxHeartbeats 1200000
section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p r z : ℝ≥0∞}
  {f h : ℕ → X → ℝ} {a b : X → ℝ}

private structure Controlled (μ : Measure X) (p : ℝ≥0∞) (f : ℕ → X → ℝ) (a : X → ℝ) : Prop where
  meas : ∀ j, AEStronglyMeasurable (f j) μ
  lim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (a x))
  bound : ∃ B, MemLp B p μ ∧ ∀ᵐ x ∂μ, ∀ j, ‖f j x‖ ≤ B x

private lemma fixed (ha : MemLp a p μ) : Controlled μ p (fun _ => a) a :=
  ⟨fun _ => ha.aestronglyMeasurable, .of_forall fun _ => tendsto_const_nhds,
    _, ha.norm, .of_forall fun _ _ => le_rfl⟩

private lemma Controlled.mul (z : ℝ≥0∞) [ENNReal.HolderTriple p r z]
    (hf : Controlled μ p f a) (hh : Controlled μ r h b) :
    Controlled μ z (fun j x => f j x * h j x) (fun x => a x * b x) := by
  obtain ⟨B,hB,bB⟩ := hf.bound
  obtain ⟨C,hC,bC⟩ := hh.bound
  refine ⟨fun j => (hf.meas j).mul (hh.meas j),?_,_,hB.mul hC,?_⟩
  · filter_upwards [hf.lim,hh.lim] with x u v using u.mul v
  · filter_upwards [bB,bC] with x u v j
    rw [norm_mul]
    exact mul_le_mul (u j) (v j) (norm_nonneg _) ((norm_nonneg _).trans (u j))

private lemma Controlled.changeLimit (hf : Controlled μ p f a) (he : a =ᵐ[μ] b) :
    Controlled μ p f b := by
  refine ⟨hf.meas,?_,hf.bound⟩
  filter_upwards [hf.lim,he] with x u v
  rwa [← v]

private lemma Controlled.mem (hf : Controlled μ p f a) : MemLp a p μ := by
  obtain ⟨B,hB,bB⟩ := hf.bound
  refine hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hf.meas hf.lim) ?_
  filter_upwards [hf.lim,bB] with x u v using le_of_tendsto u.norm (.of_forall v)

private lemma Controlled.integ [IsFiniteMeasure μ] (hf : Controlled μ p f a) (hp : 1 ≤ p) :
    Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
  obtain ⟨B,hB,bB⟩ := hf.bound
  exact tendsto_integral_of_dominated_convergence B hf.meas (hB.integrable hp)
    (fun j => bB.mono fun _ hx => hx j) hf.lim
end

open private triangle from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGraphApproximation
variable {M : Manifold} {μ : Measure M} {g : RiemannianMetric M}
  {G : TangentField M} {v : ℕ → M → ℝ}

private def len (g : RiemannianMetric M) (G : TangentField M) (x : M) :=
  Real.sqrt (g.g x (G x) (G x))

private lemma len_sq (x : M) : len g G x ^ 2 = g.g x (G x) (G x) := by
  apply Real.sq_sqrt
  by_cases h : G x = 0
  · simp [h]
  exact (g.positive x _ h).le

private lemma gradControl (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    (hv : ∀ j, ScalarOn M univ (v j)) (hg : MemLp (len g G) 2 μ)
    (he : Controlled μ 2 (fun j => len g (G - gradient g (v j))) 0) :
    Controlled μ 1 (fun j => energy g (v j)) (fun x => len g G x ^ 2) ∧
    Controlled μ 1 (fun j x => g.g x (G x) (gradient g (v j) x)) (fun x => len g G x ^ 2) := by
  let l := len g G
  let a := fun j => len g (gradient g (v j))
  let b := fun j => len g (G - gradient g (v j))
  have dist (j : ℕ) (x : M) : ‖a j x - l x‖ ≤ b j x := by
    have h := triangle g x (G x) (G x - gradient g (v j) x)
    rw [sub_sub_cancel] at h
    have i := triangle g x (gradient g (v j) x) (gradient g (v j) x - G x)
    rw [sub_sub_cancel, ← neg_sub (G x), map_neg, map_neg, LinearMap.neg_apply, neg_neg] at i
    rw [Real.norm_eq_abs,abs_le]
    change a j x ≤ l x + b j x at h
    change l x ≤ a j x + b j x at i
    constructor <;> linarith
  obtain ⟨B,hB,hb⟩ := he.bound
  have ha : Controlled μ 2 a l := by
    refine ⟨fun j => (continuousOn_univ.mp
      (gradientCalculus M hM hc hn g _ _ (hv j) (hv j)).1.continuousOn).sqrt.aestronglyMeasurable,
      ?_,_,hg.norm.add hB,?_⟩
    · filter_upwards [he.lim] with x hx
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun j => dist j x) hx)
    · filter_upwards [hb] with x hx j
      exact (norm_le_norm_add_norm_sub (l x) (a j x)).trans
        (add_le_add le_rfl ((by rw [norm_sub_rev]; exact dist j x : ‖l x - a j x‖ ≤ b j x).trans ((le_abs_self _).trans (hx j))))
  have aa := ha.mul 1 ha
  have bb := he.mul 1 he
  have ll := (fixed hg).mul 1 (fixed hg)
  simp only [← sq, show ∀ j x, a j x ^ 2 = energy g (v j) x from fun j x => len_sq x] at aa
  refine ⟨aa,?_⟩
  have pol (j : ℕ) (x : M) : g.g x (G x) (gradient g (v j) x) =
      (l x * l x + energy g (v j) x - b j x * b j x) / 2 := by
    unfold l b energy
    rw [← sq, ← sq, len_sq, len_sq]
    simp only [Pi.sub_apply,map_sub,LinearMap.sub_apply,g.symm x (gradient g (v j) x) (G x)]
    ring
  simp_rw [pol]
  obtain ⟨A,hA,hA'⟩ := aa.bound
  obtain ⟨C,hC,hC'⟩ := bb.bound
  refine ⟨fun j => (((ll.meas j).add (aa.meas j)).sub (bb.meas j)).div₀
    (aestronglyMeasurable_const (b := (2:ℝ))),?_,_,
    (((hg.mul (r := 1) hg).norm.add hA).add hC).mul_const (2:ℝ)⁻¹,?_⟩
  · filter_upwards [aa.lim,bb.lim] with x hx hy
    have H := (((tendsto_const_nhds (x := l x * l x)).add hx).sub hy).div_const 2
    simpa [l,sq,add_self_div_two] using H
  · filter_upwards [hA',hC'] with x hx hy j
    rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hx j))) (hy j))) (by norm_num)

private def value (L s t : ℝ) := t * min t L ^ (2*s)
private def slope (L s t : ℝ) := (if t < L then 1+2*s else 1) * min t L ^ (2*s)

variable {F : ℝ → ℝ → ℝ → ℝ → ℝ} {u : M → ℝ} {e : ℕ → ℝ}
private lemma profileControl [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hF : Profiles F) (hu : MemLp u p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hv : ∀ j, ScalarOn M univ (v j)) (he : ∀ j, 0 < e j ∧ e j ≤ 1)
    (he0 : Tendsto e atTop (𝓝 0))
    (hf : Controlled μ p (fun j x => (v j x - u x) / e j) 0)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) :
    Controlled μ p (fun j => F L (e j) s ∘ v j) (value L s ∘ u) ∧
    Controlled μ ⊤ (fun j => deriv (F L (e j) s) ∘ v j) (slope L s ∘ u) := by
  obtain ⟨C,hC,hb⟩ := hF.2.1 L s hs
  obtain ⟨B,hB,bb⟩ := hf.bound
  have hl := (hp.and hf.lim).mono (fun x hx =>
    hF.2.2 L s (u x) hL hs hx.1 (fun j => v j x) e (fun j => (he j).1) he0 (by
      have t := (hx.2.mul he0).add (tendsto_const_nhds (x := u x))
      simpa [div_mul_cancel₀ _ (he _).1.ne'] using t) hx.2)
  have hc (j) := hF.1 _ (he j).1 L s
  have cv (j) := continuousOn_univ.mp (hv j).continuousOn
  refine ⟨⟨fun j => ((hc j).continuous.comp (cv j)).aestronglyMeasurable,
    hl.mono fun _ h => h.1,_, (hu.norm.add hB).const_mul C,?_⟩,
    ⟨fun j => (((hc j).continuous_deriv (by simp)).comp (cv j)).aestronglyMeasurable,
    hl.mono fun _ h => h.2,_,memLp_const C,
    .of_forall fun x j => (hb _ (he j).1 (he j).2 _).2⟩⟩
  filter_upwards [bb] with x hx j
  apply ((hb _ (he j).1 (he j).2 (v j x)).1).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (norm_le_norm_add_norm_sub (u x) (v j x)).trans
  refine add_le_add le_rfl (le_trans ?_ (hx j))
  rw [norm_sub_rev,norm_div,Real.norm_of_nonneg (he j).1.le]
  exact le_div_iff₀ (he j).1 |>.mpr (mul_le_of_le_one_right (norm_nonneg _) (he j).2)


private lemma sobLimit [IsFiniteMeasure μ] {r : ℝ≥0∞} (hr : 1 ≤ r)
    {w a : ℕ → M → ℝ} {W H : M → ℝ} (hw : Controlled μ r w W)
    (ha : Controlled μ 1 a H) {A : ℝ}
    (hs : ∀ j, eLpNorm (w j) r μ ≤ ENNReal.ofReal
      (A * ((∫ x, w j x ∂μ) + ∫ x, a j x ∂μ))) :
    eLpNorm W r μ ≤ ENNReal.ofReal (A * ((∫ x, W x ∂μ) + ∫ x, H x ∂μ)) := by
  have ht := ENNReal.tendsto_ofReal (((hw.integ hr).add (ha.integ le_rfl)).const_mul A)
  by_contra! h
  obtain ⟨b,hb,ht'⟩ := exists_between h
  apply ht'.not_ge
  refine Lp.eLpNorm_le_of_ae_tendsto ?_ hw.meas hw.mem.aestronglyMeasurable hw.lim
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with j hj using (hs j).trans (le_of_lt hj)

private lemma weakTest {n : ℕ} (hn : 3 ≤ n) {Y : ℝ}
    {R V φ P : M → ℝ}
    (hV : ∀ x, V x = (Y * ‖u x‖ ^ (4 / (n - 2 : ℝ)) - R x) / coefficient n)
    (hp : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hi : Integrable P μ) (hR : Integrable (fun x => R x * (u x * φ x)) μ)
    (hW : Integrable (fun x => V x * (u x * φ x)) μ)
    (hw : (∫ x, coefficient n * P x + R x * u x * φ x ∂μ) =
      ∫ x, Y * u x ^ exponent n * φ x ∂μ) :
    (∫ x, P x ∂μ) = ∫ x, V x * (u x * φ x) ∂μ := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ) - 2 := by linarith
  have hc : 0 < coefficient n := div_pos (mul_pos (by norm_num) (by linarith)) hd
  have he : exponent n = 4 / (n - 2 : ℝ) + 1 := by
    unfold exponent
    field_simp
    ring
  have hr : (∫ x, Y * u x ^ exponent n * φ x ∂μ) =
      ∫ x, coefficient n * (V x * (u x * φ x)) + R x * (u x * φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [he,Real.rpow_add_one' hx (by positivity),hV,Real.norm_of_nonneg hx]
    field_simp
    ring
  simp_rw [mul_assoc (R _) (u _) (φ _)] at hw
  rw [hr, integral_add (hi.const_mul _) hR, integral_add (hW.const_mul _) hR,
    integral_const_mul,integral_const_mul] at hw
  exact mul_left_cancel₀ hc.ne' (add_right_cancel hw)

private lemma Controlled.term {p : ℝ≥0∞} {f : ℕ → M → ℝ} {a : M → ℝ}
    (hf : Controlled μ p f a) (j : ℕ) : MemLp (f j) p μ := by
  obtain ⟨B,hB,h⟩ := hf.bound
  exact hB.mono' (hf.meas j) (h.mono fun _ hx => hx j)

private lemma powers {q L t : ℝ} (hq : 2 ≤ q) (hL : 0 < L) (ht : 0 ≤ t) (a : ℝ) :
    let W := ‖t‖ ^ (2 : ℝ) * min ‖t‖ L ^ (q-2)
    let D := a * min ‖t‖ L ^ (q-2)
    let s := (q-2)/4
    let z := (q-2)/2
    value L s t * value L s t = W ∧ t * value L z t = W ∧
    slope L s t * slope L s t * a = (if t < L then (q/2)^2 else 1) * D ∧
    slope L z t * a = (if t < L then q-1 else 1) * D := by
  dsimp only [value,slope]
  rw [Real.norm_of_nonneg ht,Real.rpow_two,show 2*((q-2)/2) = q-2 by ring,
    show 1+(q-2) = q-1 by ring,show 1+2*((q-2)/4) = q/2 by ring]
  have h : min t L ^ (q-2) = (min t L ^ (2*((q-2)/4))) ^ 2 := by
    rw [← Real.rpow_mul_natCast (le_min ht hL.le)]
    congr 1
    push_cast
    ring
  rw [h]
  split_ifs <;> exact ⟨by ring,by ring,by ring,by ring⟩

theorem testedPowers : testedPowersType := by
  intro M hM hc hn g d hd ν hf F hF maj Y u hp _ hsol
  obtain ⟨G,hG,hw⟩ := hsol
  let p := ENNReal.ofReal (critical M.dim)
  let r := ENNReal.ofReal (critical M.dim / 2)
  let z := ENNReal.ofReal ((M.dim:ℝ)/2)
  let V := fun x => (Y * ‖u x‖ ^ (4 / (M.dim - 2 : ℝ)) - scalar g x) / coefficient M.dim
  have hn' : (3:ℝ) ≤ M.dim := by exact_mod_cast hn
  have hn0 : (0:ℝ) < M.dim := by linarith
  have hd' : 0 < (M.dim:ℝ) - 2 := by linarith
  have ht : 0 < 4 / ((M.dim:ℝ) - 2) := by positivity
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mpr (by linarith [critical_ge hn])
  have hp' : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by linarith [critical_ge hn])
  have hpp : ENNReal.HolderTriple p p r := by
    apply Real.HolderTriple.ennrealOfReal
    have h : 0 < critical M.dim := by linarith [critical_ge hn]
    exact ⟨by rw [inv_div]; ring,h,h⟩
  have hzr : ENNReal.HolderTriple z r 1 := by
    apply Real.HolderConjugate.ennrealOfReal
    unfold critical
    refine ⟨?_, by positivity,by positivity⟩
    field_simp
    ring
  have hu : MemLp u p ν.μ := criticalSobolev M hM hc hn g d hd ν hf u G hG
  have : CompactSpace M := hM.1
  have hcont := (scalarSmooth M hM hc hn g d hd ν).continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont
  have hR : MemLp (scalar g) z ν.μ :=
    (memLp_top_of_bound (continuousOn_univ.mp hcont).aestronglyMeasurable C
      (.of_forall fun x => hC x trivial)).mono_exponent le_top
  have hV : MemLp V z ν.μ := by
    have H := hu.norm_rpow_div (ENNReal.ofReal (4 / ((M.dim:ℝ)-2)))
    unfold p critical at H
    rw [ENNReal.toReal_ofReal ht.le, ← ENNReal.ofReal_div_of_pos ht,
      show 2 * (M.dim:ℝ) / (M.dim-2) / (4 / (M.dim-2)) = M.dim / 2 by field_simp; ring] at H
    exact ((H.const_mul Y).sub hR).mul_const (coefficient M.dim)⁻¹
  refine ⟨hV,?_⟩
  obtain ⟨v,e,hv,he,he0,mf,mb,sf,sb⟩ := fastApproximation M hM hc hn g d hd ν hf u G hG
  have hv' : Controlled ν.μ p (fun j x => (v j x - u x) / e j) 0 := by
    obtain ⟨B,hB,b⟩ := maj _ p hp' sf
    exact ⟨mf,b.mono fun _ h => h.2,B,hB,b.mono fun _ h => h.1⟩
  have hb : Controlled ν.μ 2 (fun j => len g (G - gradient g (v j))) 0 := by
    obtain ⟨B,hB,b⟩ := maj _ 2 (by norm_num) sb
    exact ⟨mb,b.mono fun _ h => h.2,B,hB,b.mono fun _ h => h.1⟩
  obtain ⟨en,pr⟩ := gradControl hM hc hn hv hG.2.1 hb
  obtain ⟨A,hA,H⟩ := smoothSobolev M hM hc hn g d hd ν hf
  intro q hq
  refine ⟨A,hA,fun k => ?_⟩
  let L := (k:ℝ)+1
  have hL : 0 < L := by unfold L; positivity
  let W := fun x => ‖u x‖ ^ (2:ℝ) * min ‖u x‖ L ^ (q-2)
  let D := fun x => len g G x ^ 2 * min ‖u x‖ L ^ (q-2)
  let E := fun x => (if u x < L then (q/2)^2 else 1) * D x
  let T := fun x => (if u x < L then q-1 else 1) * D x
  let s := (q-2)/4
  let t := (q-2)/2
  let f := fun a j => F L (e j) a ∘ v j
  have sm (a j) : ScalarOn M univ (f a j) :=
    (hF.1 _ (he j).1 L a).contMDiff.comp_contMDiffOn (hv j)
  have chain (a j) := (gradientCalculus M hM hc hn g _ _ (hv j) (hv j)).2.2
    _ (hF.1 _ (he j).1 L a)
  obtain ⟨fs,ds⟩ := profileControl hF hu hp hv he he0 hv' hL (show 0 ≤ s by unfold s; linarith)
  obtain ⟨ft,dt⟩ := profileControl hF hu hp hv he he0 hv' hL (show 0 ≤ t by unfold t; linarith)
  have pw := hp.mono fun x hx => powers hq hL hx (len g G x ^ 2)
  have cw : Controlled ν.μ r (fun j x => f s j x * f s j x) W :=
    (fs.mul r fs).changeLimit (pw.mono fun _ h => h.1)
  have cu : Controlled ν.μ r (fun j x => u x * f t j x) W :=
    ((fixed hu).mul r ft).changeLimit (pw.mono fun _ h => h.2.1)
  have ce := ((ds.mul ⊤ ds).mul 1 en).changeLimit (b := E) (pw.mono fun _ h => h.2.2.1)
  have ct := (dt.mul 1 pr).changeLimit (b := T) (pw.mono fun _ h => h.2.2.2)
  refine ⟨cw.mem,D,.of_forall (fun x => by unfold D; positivity),
    ce.mem.integrable le_rfl, ct.mem.integrable le_rfl,?_ ,?_⟩
  · apply sobLimit hr cw ce (A := A)
    intro j
    have heq : energy g (f s j) = fun x =>
        deriv (F L (e j) s) (v j x) * deriv (F L (e j) s) (v j x) * energy g (v j) x := by
      funext x
      unfold energy f
      rw [chain]
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring
    have hi : eLpNorm (fun x => f s j x ^ 2) r ν.μ ≤
        ENNReal.ofReal (A * ((∫ x, f s j x ^ 2 ∂ν.μ) + ∫ x, energy g (f s j) x ∂ν.μ)) :=
      (H _ (sm s j)).2.2
    rw [heq] at hi
    simpa only [sq,Function.comp_apply,f] using hi
  · have cv := (fixed hV).mul 1 cu
    refine tendsto_nhds_unique_of_eventuallyEq (ct.integ le_rfl) (cv.integ le_rfl) ?_
    refine .of_forall fun j => ?_
    refine weakTest (n := M.dim) (Y := Y) (R := scalar g) (V := V) (u := u)
      (φ := f t j) hn (fun _ => rfl) hp ((ct.term j).integrable le_rfl)
      (hR.integrable_mul (cu.term j)) ((cv.term j).integrable le_rfl) ?_
    have h := hw _ (sm t j)
    have eq (x : M) : g.g x (G x) (gradient g (f t j) x) =
        deriv (F L (e j) t) (v j x) * g.g x (G x) (gradient g (v j) x) := by
      unfold f
      rw [chain,map_smul,smul_eq_mul]
    simp_rw [eq] at h
    exact h

end IndexGeometry.GEO12.YamabeTruncatedTesting
