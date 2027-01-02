import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_03

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
namespace IndexGeometry.GEO12.Heat.C03_04
open Geometry Sobolev Radial C03_01 C03_02 Spectrum
open Radial.C0303.Bounds (size_zero size_scale size_nonneg size_mul)
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
  (μ : Volume A.g) {r : ℝ} (P : Normal A.g r) {χ : ℝ → ℝ}

open private fiberCore from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
open Radial.C0303.Bounds (pair_expansion frameVec frameVec_smooth)
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma csBound (x : M) (v w : E.fiber x) :
    (A.h.h x v w).re ≤ size A x v * size A x w := by
  let := (fiberCore A x).toNormedAddCommGroup
  let _ := fiberCore A x
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
  rw [mul_comm]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) w v)

lemma sizeContinuous {X : Type} [TopologicalSpace X] {p : X → M} {q : X}
    (hp : ContinuousAt p q) (v : ∀ z, E.fiber (p z))
    (hv : ContinuousAt (fun z => E.coord (p q) (p z) (v z)) q) :
    ContinuousAt (fun z => size A (p z) (v z)) q := by
  let a := p q
  have hc (i j : Fin E.rank) : ContinuousAt
      (fun x => A.h.h x (frameVec E a i x) (frameVec E a j x)) a :=
    (A.h.smooth _ (E.opened a) _ _ (frameVec_smooth a i) (frameVec_smooth a j)
      ).continuousOn.continuousAt ((E.opened a).mem_nhds (E.covers a))
  unfold size
  apply ContinuousAt.sqrt
  apply Complex.continuous_re.continuousAt.comp
  simp_rw [pair_expansion A a]
  have h (i : Fin E.rank) := tendsto_pi_nhds.mp hv i
  exact tendsto_finsetSum _ fun i _ => (h i).mul
    (tendsto_finsetSum _ fun j _ => (h j).mul ((hc j i).tendsto.comp hp)).star

lemma forcedBound {a B T : ℝ} (ha : Shift A a) (hb : 0 ≤ B) (ht : 0 < T)
    (u : ℝ → Field E) (hi : ∀ x, u 0 x = 0)
    (hc : ContinuousOn (fun z : ℝ × M => size A z.2 (u z.1 z.2)) (Icc 0 T ×ˢ univ))
    (hs : ∀ s ∈ Ioc 0 T, E.SectionOn univ (u s))
    (hd : ∀ s ∈ Ioc 0 T, ∀ x, ∃ d : E.fiber x,
      (∀ i, HasDerivAt (fun z => E.coord x x (u z x) i) (E.coord x x d i) s) ∧
      size A x (d + L A (u s) x) ≤ B)
    (y : M) : size A y (u T y) ≤ Real.exp (a*T) * B * T := by
  let := A.closed.1
  have ha0 : 0 ≤ a := by obtain ⟨c,hc,h,_⟩ := ha; linarith
  let p := fun s => Real.exp (-a*s)
  have hp : Continuous p := by unfold p; fun_prop
  let f := fun (z : ℝ × M) => p z.1 * size A z.2 (u z.1 z.2) - B*z.1
  have hf : ContinuousOn f (Icc 0 T ×ˢ univ) :=
    ((hp.comp continuous_fst).continuousOn.mul hc).sub (by fun_prop)
  suffices h : f (T,y) ≤ 0 by
    have hh := sub_nonpos.mp h
    dsimp [p] at hh
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_assoc] at hh
    exact hh
  by_contra! hn
  let b := B + f (T,y)/(2*T)
  have hB : B < b := lt_add_of_pos_right _ (by positivity)
  let g := fun z : ℝ × M => f z - (b-B)*z.1
  have hg : ContinuousOn g (Icc 0 T ×ˢ univ) := hf.sub (by fun_prop)
  obtain ⟨⟨s,x⟩,⟨hS,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(T,y),⟨ht.le,le_rfl⟩,trivial⟩ hg
  have ge (t : ℝ) (z : M) : g (t,z) = p t * size A z (u t z) - b*t := by
    unfold g f; dsimp; ring
  have hpos : 0 < g (s,x) := by
    refine lt_of_lt_of_le ?_ (hm (a := (T,y)) ⟨⟨ht.le,le_rfl⟩,trivial⟩)
    change 0 < f (T,y) - (b-B)*T
    unfold b; rw [add_sub_cancel_left]; field_simp; linarith
  have hs0 := hS.1.lt_of_ne (by rintro rfl; simp [ge,hi,size_zero] at hpos)
  let v := u s x
  let R := size A x v
  have hp0 : 0 < p s := Real.exp_pos _
  have hr : 0 < R := by
    rw [ge] at hpos
    exact pos_of_mul_pos_right ((mul_nonneg (hb.trans hB.le) hs0.le).trans_lt
      (sub_pos.mp hpos)) hp0.le
  have he : (A.h.h x v v).re = R^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hr |>.le)).symm
  have hmax (z : M) : size A z (u s z) ≤ R := by
    have h : g (s,z) ≤ g (s,x) := hm (a := (s,z)) ⟨hS,trivial⟩
    rw [ge,ge] at h
    exact le_of_mul_le_mul_left ((sub_le_sub_iff_right _).mp h) hp0
  have hcst := constantSolves A.g 0 1 one_pos
  have hrough := contactOfTrace A (traceFormula A) _ (hs s ⟨hs0,hS.2⟩)
    _ hcst.1 1 one_pos x hr (fun z _ => sub_le_sub_left (hmax z) _)
  rw [(hcst.2 x).unique (hasDerivAt_const (1:ℝ) (0:ℝ)),mul_zero,zero_mul] at hrough
  obtain ⟨d,hd',hres⟩ := hd s ⟨hs0,hS.2⟩ x
  have hforce := (csBound A x (d + L A (u s) x) v).trans
    (mul_le_mul_of_nonneg_right hres hr.le)
  simp only [L,A.h.add,Complex.add_re] at hforce
  have hv := shiftPointwise ha x v
  rw [he] at hv
  have hder : (A.h.h x d v).re ≤ a*R^2 + B*R := by
    change -(A.h.h x (roughLaplacian A.g A.D (u s) x) v).re ≤ 0 at hrough
    change (A.h.h x d v).re + ((A.h.h x (roughLaplacian A.g A.D (u s) x) v).re +
      (A.h.h x (A.V x v) v).re) ≤ B * R at hforce
    linarith [sq_nonneg R]
  have hu : HasDerivAt (fun t => A.h.h x (u t x) v) (A.h.h x d v) s := by
    simp_rw [fun t => metricExpansion A x x (u t x) v,metricExpansion A x x d v]
    exact HasDerivAt.fun_sum fun i _ => (hd' i).mul_const _
  have dp : HasDerivAt p (p s * (-a)) s := by
    simpa [p] using ((hasDerivAt_id' s).const_mul (-a)).exp
  have D := (dp.mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hu)).sub
    ((hasDerivAt_id' s).const_mul (b*R))
  have hleft : 0 ≤ p s * (-a) * (A.h.h x v v).re + p s * (A.h.h x d v).re - b*R*1 := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show s ∉ Iio s by simp)).mp D.hasDerivWithinAt)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs0)]
      with t (hts : t < s) (ht0 : 0 < t)
    rw [slope_def_field]
    apply div_nonneg_of_nonpos
    · apply sub_nonpos.mpr
      have h : g (t,x) ≤ g (s,x) := hm (a := (t,x)) ⟨⟨ht0.le,hts.le.trans hS.2⟩,trivial⟩
      rw [ge,ge] at h
      change p t * (A.h.h x (u t x) v).re - b*R*t ≤ p s * (A.h.h x v v).re - b*R*s
      rw [he]
      change p t * size A x (u t x) - b*t ≤ p s * R - b*s at h
      unfold p at *; dsimp only [R] at *; linarith [mul_le_mul_of_nonneg_right h hr.le,
        mul_le_mul_of_nonneg_left (csBound A x (u t x) v) (Real.exp_pos (-a*t)).le]
    · exact sub_nonpos.mpr hts.le
  rw [he] at hleft
  have hp1 : p s ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha0) hs0.le)
  linarith [mul_le_mul_of_nonneg_left hder hp0.le,
    mul_le_of_le_one_left (mul_nonneg hb hr.le) hp1, mul_lt_mul_of_pos_right hB hr]

open private repAE from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
open Radial.C0303.Bounds (frame_sum)

lemma patchNear (x : M) : patch E x ∈ 𝓝 x :=
  inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    ((E.opened x).mem_nhds (E.covers x))

include A in
lemma kernelContinuousAt {K : Kernel E} (h : SmoothKernel K)
    {Z : Type} [TopologicalSpace Z] {q : Z} {t : Z → ℝ} {x y : Z → M}
    (ht : ContinuousAt t q) (hp : 0 < t q) (hx : ContinuousAt x q)
    (hy : ContinuousAt y q) (v : ∀ z, E.fiber (y z))
    (hv : ContinuousAt (fun z => E.coord (y q) (y z) (v z)) q) :
    ContinuousAt (fun z => E.coord (x q) (x z) (K (t z) (x z) (y z) (v z))) q := by
  let a := x q
  let b := y q
  let F := fun z => (t z, chart a (x z),chart b (y z))
  have hf : ContinuousAt F q := ht.prodMk
    (((continuousOn_extChartAt a).continuousAt
      ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))).comp hx |>.prodMk
      (((continuousOn_extChartAt b).continuousAt
      ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b))).comp hy))
  have he (i j : Fin E.rank) : ContinuousAt (fun z =>
      E.coord a (x z) (K (t z) (x z) (y z) (frameVec E b j (y z))) i) q := by
    have hd (p : M) : chart p p ∈ domain E p univ :=
      ⟨p,⟨⟨mem_extChartAt_source _,E.covers _⟩,trivial⟩,rfl⟩
    refine (((h a b i j).continuousOn.continuousAt
      ((isOpen_Ioi.prod ((domainOpen A.closed E a).prod (domainOpen A.closed E b))).mem_nhds
        (show F q ∈ _ from ⟨hp,hd a,hd b⟩))).comp hf).congr ?_
    filter_upwards [hx.preimage_mem_nhds (patchNear (E := E) a),
      hy.preimage_mem_nhds (patchNear (E := E) b)] with z hz hw
    dsimp only [Function.comp_apply,F,entry,frameVec]
    rw [(chart a).left_inv hz.1,(chart b).left_inv hw.1]
  apply continuousAt_pi.mpr
  intro i
  have H : ContinuousAt (fun z => ∑ j, E.coord b (y z) (v z) j * E.coord a (x z) (K (t z) (x z) (y z) (frameVec E b j (y z))) i) q :=
    tendsto_finsetSum _ fun j _ => ((continuousAt_pi.mp hv j).mul (he i j)).tendsto
  refine H.congr ?_
  filter_upwards with z
  conv_rhs => rw [← frame_sum b (y z) (v z)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma smoothColumn {K : Kernel E} (h : SmoothKernel K) {t : ℝ} (ht : 0 < t)
    (y : M) (w : E.fiber y) : E.SectionOn univ (fun z => K t z y w) := by
  intro a i x hx
  let F := fun z : M => (t,chart x z,chart y y)
  have hd (p : M) : chart p p ∈ domain E p univ :=
      ⟨p,⟨⟨mem_extChartAt_source _,E.covers _⟩,trivial⟩,rfl⟩
  have hc (k j : Fin E.rank) := (contMDiffOn_iff_contDiffOn.mpr (h x y k j)).comp
    (show ContMDiffOn M.model 𝓘(ℝ,SpaceTime M) ∞ F (patch E x) from
      contMDiffOn_const.prodMk_space ((show ContMDiffOn M.model 𝓘(ℝ,X M) ∞ (chart x)
        (patch E x) from fun p hp => (contMDiffAt_extChartAt' (I := M.model) (x := x)
          (by simpa only [extChartAt_source] using hp.1)).contMDiffWithinAt).prodMk_space
            contMDiffOn_const))
    (fun p hp => ⟨ht,⟨p,⟨hp,trivial⟩,rfl⟩,hd y⟩)
  have hh (k j : Fin E.rank) : ScalarOn M (patch E x)
      (fun p => E.coord x p (K t p y (frameVec E y j y)) k) := by
    apply (hc k j).congr
    intro p hp
    dsimp only [Function.comp_apply,F,entry,frameVec]
    rw [(chart x).left_inv hp.1,(chart y).left_inv (mem_extChartAt_source y)]
  let s := fun j p => E.coord y y w j • K t p y (frameVec E y j y)
  have hj (j) : E.SectionOn (patch E x) (s j) := by
    apply C0303.Bounds.section_scale (f := fun _ => E.coord y y w j) contMDiffOn_const
    let u := fun l p => E.coord x p (K t p y (frameVec E y j y)) l • frameVec E x l p
    have hu : ∀ l, E.SectionOn (patch E x) (u l) := fun l =>
      C0303.Bounds.section_scale (by exact hh l j)
        (fun b k => (frameVec_smooth x l b k).mono (fun _ hp => ⟨hp.1.2,hp.2⟩))
    have H := C0303.Bounds.section_finite u hu Finset.univ
    simp only [u,frame_sum] at H
    exact H
  have H := C0303.Bounds.section_finite s hj Finset.univ
  simp only [s,← map_smul,← map_sum,frame_sum] at H
  exact ((H a i).contMDiffAt (inter_mem (patchNear x)
    ((E.opened a).mem_nhds hx.2))).contMDiffWithinAt

section Comparison
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Presentation A μ H} {T : ℝ → H →L[ℂ] H} {K J : Kernel E}

lemma shifted {a B t δ : ℝ} (ha : Shift A a) (hb : 0 ≤ B) (ht : 0 < t) (hδ : 0 < δ)
    (hk : IsKernel A μ Q T K) (he : Evolution A μ Q T) (hj : SmoothKernel J)
    (y : M) (w : E.fiber y)
    (hr : ∀ s ∈ Ioc 0 t, ∀ x, ∃ d : E.fiber x,
      (∀ i, HasDerivAt (fun z => E.coord x x (J z x y w) i) (E.coord x x d i) (s+δ)) ∧
      size A x (d + L A (fun z => J (s+δ) z y w) x) ≤ B) :
    ∀ᵐ x ∂μ.ν.μ, ∃ v : E.fiber x,
      E.coord x x v = (∫ z, E.coord x x (K t x z (J δ z y w)) ∂μ.ν.μ) ∧
      size A x (J (t+δ) x y w - v) ≤ Real.exp (a*t) * B * t := by
  obtain ⟨D⟩ := Scale.partition_exists A.closed E
  obtain ⟨W⟩ := exists_resolution Q D
  let f : E.sections := ⟨_,smoothColumn hj hδ y w⟩
  have hf := smoothRep (A := A) (μ := μ) f ((W.regular f _).mpr rfl)
  obtain ⟨v,hv,hs,hrep,hini⟩ := he.1 (W.j f)
  obtain ⟨g,hg,hg'⟩ := hk.2 t ht _ _ hf
  let u : ℝ → Field E := fun s x => J (s+δ) x y w - (if 0 < s then v s else f).val x
  have hu (s : ℝ) (hp : 0 < s) : u s = fun x => J (s+δ) x y w - (v s).val x := by
    simp [u,hp]
  have hsec (s : ℝ) (hp : 0 < s) : E.SectionOn univ (u s) := by
    rw [hu s hp]
    intro p i
    simp only [map_sub,Pi.sub_apply]
    exact (smoothColumn hj (add_pos hp hδ) y w p i).sub ((v s).property p i)
  filter_upwards [repAE D hg' (hrep t ht)] with x hx
  refine ⟨g x,coord_action A μ K f.val g t hg x x,?_⟩
  rw [hx]
  change size A x ((fun z => J (t+δ) z y w - (v t).val z) x) ≤ _
  rw [← hu t ht]
  apply forcedBound A ha hb ht u _ _ (fun s h => hsec s h.1) _ x
  · intro z
    simp [u,f]
  · rintro ⟨s,z⟩ ⟨hS,_⟩
    apply ContinuousAt.continuousWithinAt
    apply sizeContinuous A continuousAt_snd
    simp only [u,map_sub]
    refine (kernelContinuousAt A hj (t := fun p : ℝ × M => p.1+δ)
      (continuousAt_fst.add continuousAt_const) (add_pos_of_nonneg_of_pos hS.1 hδ)
      continuousAt_snd continuousAt_const (fun _ => w) continuousAt_const).sub ?_
    exact continuousAt_pi.mpr fun i => localInitial A.closed hv (hini f hf) z i s hS.1 z
      ⟨mem_extChartAt_source _,E.covers _⟩
  · intro s hS z
    obtain ⟨d,hd,hb'⟩ := hr s hS z
    refine ⟨d + L A (v s).val z,fun i => ?_,?_⟩
    · have h := ((hd i).scomp s ((hasDerivAt_id' s).add_const δ)).sub ((hs s hS.1).2 z i)
      simp only [one_smul,mul_one,sub_neg_eq_add,Function.comp_def] at h
      simp only [map_add,Pi.add_apply]
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hS.1] with r hr'
      simp only [hu r hr',map_sub,Pi.sub_apply]
    · rw [C0303.L_combine (r := (-1:ℂ)) A isOpen_univ (mem_univ z)
        (hsec s hS.1) (v s).property (smoothColumn hj (add_pos hS.1 hδ) y w)
        (fun p _ => by simp [hu s hS.1,sub_eq_add_neg,add_comm]),neg_one_smul,
        ← add_assoc,add_neg_cancel_right]
      exact hb'
end Comparison

open Radial.C0303 (sizeVector normalMap normalJac)

lemma gaussianLimit (B : ℝ × X M → Fin E.rank → ℂ) (hc : Continuous B)
    (hz : ∀ s v, r ≤ sizeVector v → B (s,v) = 0) :
    Tendsto (fun s => ∫ v, heatFactor M.dim s v • B (s,v))
      (𝓝[>] (0:ℝ)) (𝓝 (B (0,0))) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (C0303.disk_isCompact (M := M) r)).exists_bound_of_continuousOn hc.continuousOn
  let G := fun s : ℝ => ∫ v, gaussian M.dim v • B (s,Real.sqrt s • v)
  have hG : ContinuousAt G 0 := by
    refine continuousAt_of_dominated (F := fun s v => gaussian M.dim v • B (s,Real.sqrt s • v))
      (.of_forall fun s => (gaussian_integrable _).aestronglyMeasurable.smul
        (show Continuous (fun v => B (s,Real.sqrt s • v)) by fun_prop).aestronglyMeasurable)
      ?_ ((gaussian_integrable M.dim).norm.mul_const (max C 0))
      (ae_of_all _ fun v => by fun_prop)
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with s hs
    refine ae_of_all _ fun v => ?_
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h : sizeVector (M := M) (Real.sqrt s • v) ≤ r
    · exact (hC (s,Real.sqrt s • v) ⟨hs,h⟩).trans (le_max_left _ _)
    · rw [hz s _ (le_of_not_ge h),norm_zero]
      exact le_max_right _ _
  have h0 : G 0 = B (0,0) := by simp [G,integral_smul_const,gaussian_mass]
  rw [← h0]
  apply (hG.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (integral_heatFactor hs (fun v => B (s,v))).symm

lemma columnLimit (hχ : cutoff r χ) {m : ℕ} {u : ℕ → Coeff E}
    (hu : ∀ j, smoothCoeff A P (u j)) (h₀ : leading A P (u 0))
    {K : Kernel E} (hk : SmoothKernel K) {t : ℝ} (ht : 0 < t)
    (x y : M) (w : E.fiber y) :
    Tendsto (fun s => ∫ z, E.coord x x (K t x z (kernel A P χ m u s z y w)) ∂μ.ν.μ)
      (𝓝[>] (0:ℝ)) (𝓝 (E.coord x x (K t x y w))) := by
  obtain ⟨W,b,hb⟩ := localNormal_exists μ (C0303.normalGeometry A μ P) y
  have ho := hb.2.2.2.1 y hb.2.1
  obtain ⟨he,hj⟩ := hb.2.2.2.2.1 y hb.2.1
  let e := normalMap P (b y)
  let B := fun q : ℝ × X M => (normalJac P (b y) q.2 * χ (sizeVector q.2)) •
    ∑ j ∈ Finset.range (m+1), (q.1:ℂ)^j • E.coord x x
      (K t x (e q.2) (u j (e q.2) y w))
  have hz (s v) (h : r ≤ sizeVector (M := M) v) : B (s,v) = 0 := by
    have h' : χ (sizeVector (M := M) v) = 0 := by
      by_contra hn
      exact h.not_gt (hχ.2.2 (subset_tsupport χ hn))
    simp [B,h']
  have hc : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hr : ContinuousAt (fun p : ℝ × X M => sizeVector p.2) q :=
      (euclideanRadius_continuous M).continuousAt.comp continuousAt_snd
    by_cases h : sizeVector q.2 < r
    · have hv : q.2 ∈ e.source := (normalMap_mem P ho _).mpr (h.trans P.lt)
      have hq : ContinuousAt (fun p : ℝ × X M => e p.2) q :=
        (e.continuousAt hv).comp continuousAt_snd
      have hd := ((normalJac_continuous P μ (b y)).continuousAt
        (e.open_source.mem_nhds hv)).comp (f := fun p : ℝ × X M => p.2) (x := q)
          continuousAt_snd
      unfold B
      apply (hd.mul (hχ.1.continuous.continuousAt.comp hr)).smul
      apply tendsto_finsetSum
      intro j _
      have hs := C0303.Bounds.coeff_section A P (hu j) y w
      have hxy : tube A P (e q.2) y := normalMap_tube hb hb.2.1 h
      have ha : ContinuousAt (fun p : ℝ × X M =>
          E.coord (e q.2) (e p.2) (u j (e p.2) y w)) q :=
        continuousAt_pi.mpr fun i => ((hs (e q.2) i).continuousOn.continuousAt
          (inter_mem ((C0303.Bounds.tube_open A P y).mem_nhds hxy)
            ((E.opened _).mem_nhds (E.covers _)))).comp (f := fun p : ℝ × X M => e p.2) (x := q) hq
      exact ((show ContinuousAt (fun p : ℝ × X M => (p.1:ℂ)^j) q by fun_prop).smul
        (kernelContinuousAt A hk continuousAt_const ht continuousAt_const hq
          (fun p => u j (e p.2) y w) ha (x := fun _ => x))).tendsto
    · have hout : sizeVector q.2 ∉ tsupport χ := fun h' => h (hχ.2.2 h')
      apply (continuousAt_const (y := (0 : Fin E.rank → ℂ))).congr_of_eventuallyEq
      filter_upwards [hr ((isClosed_tsupport χ).isOpen_compl.mem_nhds hout)] with z hz'
      have hc' : χ (sizeVector z.2) = 0 := by
        by_contra hn
        exact hz' (subset_tsupport χ hn)
      simp only [B,hc',mul_zero,zero_smul]
  have h0 : B (0,0) = E.coord x x (K t x y w) := by
    have h1 : χ 0 = 1 := hχ.2.1.self_of_nhds
    unfold B e
    dsimp only
    rw [he,hj,Finset.sum_eq_single 0]
    · simp [C0303.sizeVector,h1,h₀.1]
    · intro j _ hn
      simp [zero_pow hn]
    · simp
  rw [← h0]
  apply (gaussianLimit (M := M) (E := E) B hc hz).congr'
  refine Eventually.of_forall fun s => Eq.symm ?_
  let F := fun z => E.coord x x (K t x z (kernel A P χ m u s z y w))
  have hg : Continuous (fun v => heatFactor M.dim s v • B (s,v)) :=
    (show Continuous (heatFactor M.dim s) by unfold heatFactor; fun_prop).smul
      (hc.comp (continuous_const.prodMk continuous_id))
  refine (normal_integral_pullback P μ ho (F := F) ?_ hg ?_ ?_).2
  · intro z hz'
    have h : ¬ tube A P z y := fun h => hz' h.1
    simp [F,kernel,h]
  · intro v hv
    rw [hz s v hv,smul_zero]
  · intro v hv
    have hr : radius A.g y ((P.e y).symm (e v)) = sizeVector v := by
      rw [euclideanRadius_frame ho]
      exact congrArg (radius A.g y) ((P.e y).left_inv ((C0303.normalMap_source P).mp hv))
    by_cases h : sizeVector v < r
    · have hxy : tube A P (e v) y := normalMap_tube hb hb.2.1 h
      have hsq : sizeVector v ^ 2 = ∑ i, v i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      change normalJac P (b y) v • F (e v) = _
      simp only [F,kernel,ite_eq_left hxy,hr,hsq,LinearMap.smul_apply,LinearMap.sum_apply,
        map_smul,map_sum,B,heatFactor]
      rw [Complex.coe_smul,smul_smul,smul_smul]
      congr 1
      ring
    · have hn : ¬tube A P (e v) y := fun ht => h (hr ▸ ht.2)
      change normalJac P (b y) v • F (e v) = _
      rw [hz s v (le_of_not_gt h)]
      simp [F,kernel,hn]

lemma sizeDiffContinuous {J K : Kernel E} (hj : SmoothKernel J) (hk : SmoothKernel K)
    {t : ℝ} (ht : 0 < t) (y : M) (w : E.fiber y) :
    Continuous (fun x => size A x (J t x y w - K t x y w)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply sizeContinuous A continuousAt_id
  simp only [map_sub]
  exact (kernelContinuousAt A hj continuousAt_const ht continuousAt_id continuousAt_const
    (fun _ => w) continuousAt_const).sub (kernelContinuousAt A hk continuousAt_const ht
      continuousAt_id continuousAt_const (fun _ => w) continuousAt_const)

section Limit
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Presentation A μ H} {T : ℝ → H →L[ℂ] H} {K : Kernel E}

lemma limitBound {a B t : ℝ} (ha : Shift A a) (hb : 0 ≤ B) (ht : 0 < t)
    (hk : IsKernel A μ Q T K) (he : Evolution A μ Q T)
    (hχ : cutoff r χ) {m : ℕ} {u : ℕ → Coeff E}
    (hu : ∀ j, smoothCoeff A P (u j)) (h₀ : leading A P (u 0))
    (hj : SmoothKernel (kernel A P χ m u)) (y : M) (w : E.fiber y)
    (hr : ∀ s ∈ Ioc 0 (2*t), ∀ x, ∃ d : E.fiber x,
      (∀ i, HasDerivAt (fun z => E.coord x x (kernel A P χ m u z x y w) i)
        (E.coord x x d i) s) ∧
      size A x (d + L A (fun z => kernel A P χ m u s z y w) x) ≤ B) :
    ∀ x, size A x (kernel A P χ m u t x y w - K t x y w) ≤ Real.exp (a*t)*B*t := by
  let J := kernel A P χ m u
  let C := Real.exp (a*t)*B*t
  letI := openPositive A.closed μ
  suffices h : ∀ᵐ x ∂μ.ν.μ, size A x (J t x y w - K t x y w) ≤ C by
    exact fun x => closure_minimal (Subset.refl _) (isClosed_le
      (sizeDiffContinuous A hj hk.1 ht y w) continuous_const) (Measure.dense_of_ae h x)
  obtain ⟨δ,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let V := fun n x => (E.coord x x).symm
    (∫ z, E.coord x x (K t x z (J (δ n) z y w)) ∂μ.ν.μ)
  have h (n) : ∀ᵐ x ∂μ.ν.μ, δ n ≤ t → size A x (J (t+δ n) x y w - V n x) ≤ C := by
    by_cases hn : δ n ≤ t
    · have hs := shifted A μ ha hb ht (hp n) hk he hj y w
        (fun s hS => hr _ ⟨add_pos hS.1 (hp n),by linarith [hS.2]⟩)
      filter_upwards [hs] with x hx _
      obtain ⟨v,hv,hb'⟩ := hx
      have hv' : V n x = v := (E.coord x x).symm_apply_eq.mpr hv.symm
      rw [hv']
      exact hb'
    · exact ae_of_all _ fun x h => (hn h).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  have hV : Tendsto (fun n => E.coord x x (V n x)) atTop (𝓝 (E.coord x x (K t x y w))) := by
    simp only [V,LinearEquiv.apply_symm_apply]
    exact (columnLimit A μ P hχ (m := m) hu h₀ hk.1 ht x y w).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall hp⟩)
  have hJ : ContinuousAt (fun s => E.coord x x (J s x y w)) t :=
    kernelContinuousAt A hj continuousAt_id ht continuousAt_const continuousAt_const
      (fun _ => w) continuousAt_const
  let F := fun z => size A x ((E.coord x x).symm z)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply sizeContinuous A (p := fun _ => x) continuousAt_const
    simp only [LinearEquiv.apply_symm_apply]
    exact continuousAt_id
  have Ht := (hc.tendsto _).comp ((hJ.tendsto.comp
    (show Tendsto (fun n => t + δ n) atTop (𝓝 t) by simpa using hd.const_add t)).sub hV)
  simp only [Function.comp_def,F,map_sub,LinearEquiv.symm_apply_apply] at Ht
  exact le_of_tendsto Ht ((hd.eventually (gt_mem_nhds ht)).mono fun n hn => hx n hn.le)

end Limit

open Radial.C0303.Bounds in
lemma coeffBound (G : C0303.Properties A P) (hχ : cutoff r χ)
    {c : Coeff E} (hc : smoothCoeff A P c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, tube A P x y → ∀ w : E.fiber y,
      size A x (cut A P χ y x • c x y w) ≤ B * size A y w := by
  obtain ⟨_,d,_,hd,hlt,_,hz⟩ := cut_radii hχ
  let F := fun (p : M × M) (w : E.fiber p.2) =>
    size A p.1 (cut A P χ p.2 p.1 • c p.1 p.2 w)
  have hom (p : M × M) (w : E.fiber p.2) (s : ℝ) (hs : 0 ≤ s) :
      F p ((s : ℂ) • w) = s * F p w := by
    unfold F
    rw [map_smul,smul_comm,size_scale A _ _ hs]
  obtain ⟨B,hB,h⟩ := compact_bound A _ (G.compact d hd hlt) F
    (fun p _ => hom p) (by
      intro b q hq hb
      let φ := fun z : Input E => (z.1.1,z.1.2,z.2)
      have hφ : Continuous φ := by unfold φ; fun_prop
      have hm : φ q ∈ window A P q.1.1 b :=
        ⟨⟨mem_extChartAt_source _,E.covers _⟩,hb,hq.1⟩
      have H := Family.scale (cut_joint A P G hχ q.1.1 b) (coeff_family A P hc q.1.1 b)
      exact ((Family.size_cont A H (fun _ h => h.1.2)).continuousAt
        ((window_open A P G q.1.1 b).mem_nhds hm)).comp (f := φ) hφ.continuousAt)
  refine ⟨B,hB,fun x y hxy w => ?_⟩
  rcases le_or_gt (radius A.g y ((P.e y).symm x)) d with hl|hl
  · exact h (x,y) ⟨hxy,hl⟩ w
  simp only [cut,hz _ hl,Complex.ofReal_zero,zero_smul,size_zero]
  exact mul_nonneg hB (size_nonneg A _ _)

lemma truncate (G : C0303.Properties A P) (hχ : cutoff r χ)
    {u : ℕ → Coeff E} (hu : ∀ j, smoothCoeff A P (u j))
    (N m : ℕ) (hm : N ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x y (w : E.fiber y),
      size A x (kernel A P χ m u t x y w - kernel A P χ N u t x y w) ≤
        B * t ^ ((N:ℝ)+1-(M.dim:ℝ)/2) * size A y w := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨0,le_rfl,by simp [size_zero]⟩
  | succ m hm ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨D,hD,hd⟩ := coeffBound A P G hχ (hu (m+1))
    let c := (4 * Real.pi) ^ (-(M.dim:ℝ)/2)
    have hc : 0 ≤ c := by unfold c; positivity
    refine ⟨B+c*D,by positivity,fun t ht x y w => ?_⟩
    have hw := size_nonneg A y w
    have ht0 := ht.1
    by_cases hx : tube A P x y
    · let R := radius A.g y ((P.e y).symm x)
      let v := C0303.Bounds.cut A P χ y x • u (m+1) x y w
      let s := weight M.dim (m+1) 1 R t
      have hs : 0 ≤ s := by unfold s weight; positivity
      have he : kernel A P χ (m+1) u t x y w - kernel A P χ N u t x y w =
          (kernel A P χ m u t x y w - kernel A P χ N u t x y w) + (s:ℂ) • v := by
        rw [kernel_sum A P χ (m+1) u hx,kernel_sum A P χ m u hx]
        dsimp only
        rw [Finset.sum_range_succ,LinearMap.add_apply,LinearMap.smul_apply,add_sub_right_comm]
        unfold v s C0303.Bounds.cut R
        rw [smul_smul,← Complex.ofReal_mul]
        congr 3
        unfold weight
        ring
      rw [he,add_mul,add_mul]
      refine (size_add_le A x _ _).trans (add_le_add (h t ht x y w) ?_)
      rw [size_scale A _ _ hs]
      have hp : s ≤ c * t ^ ((N:ℝ)+1-(M.dim:ℝ)/2) := by
        apply (weight_bound (m+1) M.dim ht0 R).trans
        apply mul_le_mul_of_nonneg_left _ hc
        apply Real.rpow_le_rpow_of_exponent_ge ht0 ht.2
        push_cast
        gcongr
      exact (mul_le_mul hp (hd x y hx w) (size_nonneg A _ _) (by positivity)).trans_eq
        (by ring)
    · simp only [kernel,ite_eq_right hx,LinearMap.zero_apply,sub_self,size_zero]
      positivity

lemma diagonalBound (G : C0303.Properties A P) (hχ : cutoff r χ) {u : ℕ → Coeff E}
    {N : ℕ} {K : Kernel E} {C t : ℝ} (ht : 0 < t) (x : M) (w : E.fiber x)
    (h : size A x (K t x x w - kernel A P χ N u t x x w) ≤
      C * t ^ ((N:ℝ)+1-(M.dim:ℝ)/2) * size A x w) :
    size A x ((((4 * Real.pi * t) ^ ((M.dim:ℝ)/2) : ℝ) : ℂ) • K t x x w -
        ∑ j ∈ Finset.range (N+1), (t:ℂ)^j • u j x x w) ≤
      ((4*Real.pi)^((M.dim:ℝ)/2)*C) * t ^ (N+1) * size A x w := by
  have hzero : radius A.g x 0 = 0 := by
    simpa using C0303.Bounds.radius_smul A.g x 0 0
  have hmem := C0303.normal_mem P (y := x) (v := 0) (hzero ▸ P.pos)
  have hsym := (P.e x).left_inv hmem
  rw [G.center] at hsym
  have hxx : tube A P x x := by
    have h := C0303.normal_tube P (y := x) (v := 0) (hzero ▸ P.pos)
    rwa [G.center] at h
  let d := (M.dim:ℝ)/2
  let a := (4 * Real.pi * t)^d
  have ha : 0 < a := by unfold a; positivity
  have he : (a:ℂ) • kernel A P χ N u t x x w =
      ∑ j ∈ Finset.range (N+1), (t:ℂ)^j • u j x x w := by
    have hone : χ 0 = 1 := hχ.2.1.self_of_nhds
    simp only [kernel,ite_eq_left hxx,hsym,hzero,hone,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,one_mul,mul_one,
      LinearMap.smul_apply,LinearMap.sum_apply,smul_smul,← Complex.ofReal_mul]
    rw [neg_div,Real.rpow_neg (by positivity),show (4 * Real.pi * t)^d = a from rfl,
      mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_smul]
  rw [← he,← smul_sub,size_scale A _ _ ha.le]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  change (4 * Real.pi * t)^d * (C * t ^ ((N:ℝ)+1-d) * size A x w) =
    (4*Real.pi)^d*C * t^(N+1) * size A x w
  rw [Real.mul_rpow (by positivity) ht.le,Real.rpow_sub ht,Real.rpow_add_one ht.ne',
    Real.rpow_natCast,pow_succ]
  have : 0 < t^d := by positivity
  field_simp

lemma uniformBound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : Presentation A μ H} {T : ℝ → H →L[ℂ] H} {K : Kernel E}
    (hk : IsKernel A μ Q T K) (he : Evolution A μ Q T)
    (G : C0303.Properties A P) (hχ : cutoff r χ) {u : ℕ → Coeff E}
    (hu : ∀ j, smoothCoeff A P (u j)) (h₀ : leading A P (u 0))
    (hs : ∀ m, SmoothKernel (kernel A P χ m u))
    (hr : ∀ m, residual A m (kernel A P χ m u)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) (1/2), ∀ x y (w : E.fiber y),
      size A x (K t x y w - kernel A P χ N u t x y w) ≤
        C * t ^ ((N:ℝ)+1-(M.dim:ℝ)/2) * size A y w := by
  let m := N + M.dim
  let p := (m:ℝ) - (M.dim:ℝ)/2
  have hp : 0 ≤ p := by unfold p m; push_cast; linarith
  obtain ⟨a,ha⟩ := exists_shift A
  have ha0 : 0 ≤ a := by obtain ⟨c,hc,h,_⟩ := ha; linarith
  obtain ⟨D,hD,hd⟩ := hr m
  obtain ⟨B,hB,hb⟩ := truncate A P G hχ hu N m (Nat.le_add_right _ _)
  refine ⟨Real.exp a * D * (2:ℝ)^p+B,by positivity,?_⟩
  rintro t ⟨ht,ht'⟩ x y w
  have ht1 : t ≤ 1 := by linarith
  have hw := size_nonneg A y w
  let b := D * (2*t)^p * size A y w
  have hres := limitBound A μ P (B := b) ha (by unfold b; positivity) ht hk he hχ
    hu h₀ (hs m) y w (by
      intro s hs z
      obtain ⟨v,hv,h⟩ := hd s ⟨hs.1,by linarith [hs.2]⟩ z y w
      refine ⟨v,hv,h.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1.le hs.2 hp) hD) hw) x
  let J := kernel A P χ m u t x y w
  let F := kernel A P χ N u t x y w
  have hrev : size A x (K t x y w - J) = size A x (J - K t x y w) := by
    rw [← neg_sub J,← neg_one_smul ℂ,size_mul,norm_neg,norm_one,one_mul]
  change size A x (K t x y w - F) ≤ _
  rw [← sub_add_sub_cancel (K t x y w) J F,add_mul,add_mul]
  refine (size_add_le A x _ _).trans (add_le_add ?_ (hb t ⟨ht,ht1⟩ x y w))
  rw [hrev]
  refine hres.trans ?_
  have ht2 := Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0 ht1)
  have hpow : t ^ (p+1) ≤ t ^ ((N:ℝ)+1-(M.dim:ℝ)/2) := by
    apply Real.rpow_le_rpow_of_exponent_ge ht ht1
    unfold p m; push_cast; linarith
  calc
    _ = Real.exp (a*t) * D * (2:ℝ)^p * t ^ (p+1) * size A y w := by
      unfold b
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,Real.rpow_add_one ht.ne']
      ring
    _ ≤ _ := by gcongr

/-- C03.04. Compare each shifted parametrix column with its exact evolution,
then remove the shift and truncate the common transport series. -/
theorem shortTime : expansion := by
  intro M E A μ r P χ hχ
  have G := C0303.normalGeometry A μ P
  obtain ⟨c,hl,hc,h⟩ := C0303.leadingExists A μ P
  have ht := fun x y hxy => (h x y hxy).2
  choose step hstep using C0303.transport_step P μ hc (fun x y hxy => (h x y hxy).1) ht
  let v : ℕ → {f : Coeff E // smoothCoeff A P f} := Nat.rec ⟨c,hc⟩ step
  let u := fun j => (v j).val
  have hu : ∀ j, smoothCoeff A P (u j) := fun j => (v j).property
  have hs (m : ℕ) := smooth_kernel_of_radius A P hχ m u (fun j _ => hu j) G.continuous G.square
  have hr (m : ℕ) := series_residual A P χ μ hχ m u (fun j _ => hu j)
    (fun x y hxy w => ⟨ht x y hxy w,fun j _ => hstep j (v j) x y hxy w⟩)
  refine ⟨u,hu,hl,fun N => ⟨hs N,initial_of_local_geometry μ hχ G.symmetry
    (localNormal_exists μ G) (fun j _ => hu j) hl,hr N,?_⟩⟩
  intro H ng ip cs Q T K hk he
  obtain ⟨C,hC,hb⟩ := uniformBound A μ P hk he G hχ hu hl hs hr N
  let D := (4*Real.pi)^((M.dim:ℝ)/2)*C
  refine ⟨max C D,1/2,hC.trans (le_max_left _ _),by norm_num,?_⟩
  intro t ht
  have hp := ht.1
  constructor
  · intro x y w
    have hw := size_nonneg A y w
    exact (hb t ht x y w).trans (by gcongr; exact le_max_left _ _)
  · intro x w
    have hw := size_nonneg A x w
    exact (diagonalBound A P G hχ hp x w (hb t ht x x w)).trans
      (by gcongr; exact le_max_right _ _)

end IndexGeometry.GEO12.Heat.C03_04
