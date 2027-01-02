import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A09
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12
open WeakCylinders SmallNorm Specs.IndexGeometry.GEO12
open private extremes osc_le from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillation
namespace Backward
variable {n : ℕ} {R r l L D d F : ℝ} {c : Point n} {A : Diffusion n}
  {B : Field n} {f w : Scalar n}

lemma restrictSolution {U V : Set (Point n)} (hw : WeakSolution U l L d F A B f w)
    (s : V ⊆ U) : WeakSolution V l L d F A B f w := by
  have h : measureOn V ≤ measureOn U := Measure.restrict_mono s le_rfl
  obtain ⟨⟨hl,hL,hd,hA,hB,hAB⟩,⟨hF,hf,hb⟩,hm,g,⟨hw,hg,hk,hgrad⟩,he⟩ := hw
  have liftTest {φ : Scalar n} (hp : Test V φ) : Test U φ :=
    ⟨hp.1,hp.2.1,hp.2.2.trans s⟩
  have eq {φ : Scalar n} (hp : Test V φ) (u : Scalar n)
      (hu : ∀ z ∉ tsupport φ, u z = 0) :
      (∫ z, u z ∂measureOn V) = ∫ z, u z ∂measureOn U := by
    have aux {W} (hs : tsupport φ ⊆ W) :
        (∫ z, u z ∂measureOn W) = ∫ z, u z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hu z (mt (@hs z) hz))
    exact (aux hp.2.2).trans (aux (liftTest hp).2.2).symm
  refine ⟨⟨hl,hL,hd,hA.mono_measure h,hB.mono_measure h,hAB.filter_mono (ae_mono h)⟩,
    ⟨hF,hf.mono_measure h,hb.filter_mono (ae_mono h)⟩,hm.mono_measure h,g,
    ⟨hw.mono_measure h,hg.mono_measure h,fun K t => hk K (t.trans s),?_⟩,?_⟩
  · intro φ hp v
    rw [eq hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]),
        eq hp _ (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])]
    exact hgrad φ (liftTest hp) v
  · intro φ hp
    unfold WeakCylinders.residual
    rw [eq hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz])]
    exact he φ (liftTest hp)

lemma oscMono {a : Point n} (hw : MemLp w ⊤ (measureOn (Q R c))) (hr : 0 < r)
    (hs : Q r a ⊆ Q R c) : oscillation (Q r a) w ≤ oscillation (Q R c) w :=
  osc_le hr ((extremes hw).filter_mono (ae_mono (show measureOn (Q r a) ≤ measureOn (Q R c)
    from Measure.restrict_mono hs le_rfl)))

lemma nonnegOsc (hw : MemLp w ⊤ (measureOn (Q R c))) (hR : 0 < R) :
    0 ≤ oscillation (Q R c) w := by
  have hp : 0 < volume (Q R c) := (isOpen_Ioo.prod Metric.isOpen_ball).measure_pos _
    ⟨(c.1-R^2/2,c.2),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,Metric.mem_ball_self hR⟩
  have : (ae (measureOn (Q R c))).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
  obtain ⟨z,hz⟩ := (extremes hw).exists
  exact sub_nonneg.mpr (hz.1.trans hz.2)

def Decay (n : ℕ) (l L D α C : ℝ) : Prop :=
  ∀ {R : ℝ} {c : Point n} {d F : ℝ} {A : Diffusion n} {B : Field n} {f w : Scalar n},
    0 < R → R*d ≤ D → WeakSolution (Q R c) l L d F A B f w →
    ∀ r : ℝ, 0 < r → r ≤ R → oscillation (Q r c) w ≤
      C * (r/R)^α * (oscillation (Q R c) w + R^2*F)

lemma getDecay (n : ℕ) (hl : 0 < l) (hL : l ≤ L) (hD : 0 ≤ D) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 1 ≤ C ∧ Decay n l L D α C := by
  obtain ⟨μ,hμ,K,hK,step⟩ := IndexGeometry.GEO12.Oscillation.contraction n l L D hl hL hD
  have hc : Continuous (fun a : ℝ => (1/4:ℝ)^a) := by fun_prop
  have ht : ∀ᶠ a : ℝ in 𝓝[>] 0, 1-μ/4 < (1/4:ℝ)^a :=
    (hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by
      simp only [Real.rpow_zero]; linarith [hμ.1])))
  obtain ⟨α,hq,ha,h1⟩ := (ht.and ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  change 0 < α at ha
  change α < (1:ℝ) at h1
  let q := (1/4:ℝ)^α
  let M := 1+8*K
  have hm : 1 ≤ M := by unfold M; linarith
  have hq' : 3/4 ≤ q := by unfold q; linarith [hμ.2]
  have hp : 0 < q := by linarith
  refine ⟨α,⟨ha,h1⟩,2*M,by linarith,?_⟩
  intro R c d F A B f w hR hd hw r hr hrR
  have hF := hw.2.1.1
  have hW := nonnegOsc hw.2.2.1 hR
  let E (t : ℝ) := oscillation (Q t c) w + M*t^2*F
  have iter (t : ℝ) (ht : 0 < t) (htR : t ≤ R) : E (t/4) ≤ q * E t := by
    have hs := restrictSolution hw (nested c ht.le htR)
    have hh := step ht ((mul_le_mul_of_nonneg_right htR hw.1.2.2.1).trans hd) hs
    have ho := mul_le_mul_of_nonneg_right (show 1-μ/4 ≤ q from hq.le)
      (nonnegOsc hs.2.2.1 ht)
    have hk : K + M/16 ≤ q*M := by
      have := mul_le_mul_of_nonneg_right hq' (show 0 ≤ M by linarith)
      unfold M at this ⊢
      linarith
    unfold E
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ t^2*F by positivity)]
  have small (j : ℕ) : R*(1/4:ℝ)^j ≤ R :=
    mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have bound (j : ℕ) : E (R*(1/4:ℝ)^j) ≤ q^j * E R := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show R*(1/4:ℝ)^(j+1) = R*(1/4:ℝ)^j/4 by rw [pow_succ]; ring,
        pow_succ',mul_assoc]
      exact (iter _ (by positivity) (small j)).trans (mul_le_mul_of_nonneg_left ih hp.le)
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).mpr hrR) (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have hj : r ≤ R*(1/4:ℝ)^j := by rw [mul_comm]; exact (div_le_iff₀ hR).mp hhi
  have hi : q^(j+1) ≤ (r/R)^α := by
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm α,Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo.le ha.le
  rw [pow_succ] at hi
  have hu : q^j ≤ 2*(r/R)^α := by nlinarith [pow_pos hp j]
  have hM : 0 ≤ M := by linarith
  refine (oscMono (hw.2.2.1.mono_measure (show measureOn (Q (R*(1/4:ℝ)^j) c) ≤
    measureOn (Q R c) from Measure.restrict_mono (nested c (by positivity) (small j)) le_rfl))
    hr (nested c hr.le hj)).trans ?_
  refine (le_add_of_nonneg_right (show 0 ≤ M*(R*(1/4:ℝ)^j)^2*F by positivity)).trans
    ((bound j).trans ?_)
  have he : E R ≤ M*(oscillation (Q R c) w + R^2*F) := by
    unfold E
    nlinarith
  calc
    _ ≤ (2*(r/R)^α)*(M*(oscillation (Q R c) w + R^2*F)) :=
      mul_le_mul hu he (by unfold E; positivity) (by positivity)
    _ = _ := by ring

/-- Choose simultaneous values in the essential ranges (closed intervals)
on all interior cylinders, also at their tops on the final slice. -/
def Fits (R : ℝ) (c : Point n) (w v : Scalar n) : Prop :=
  ∀ (s : ℝ) (a : Point n), Q s a ⊆ Q R c → ∀ z ∈ upToTop s a,
    z.1 < a.1 ∨ a.1 = c.1 →
    v z ∈ Icc (essInf w (measureOn (Q s a))) (essSup w (measureOn (Q s a)))

lemma representative (hw : MemLp w ⊤ (measureOn (Q R c))) :
    ∃ v, v =ᵐ[measureOn (Q R c)] w ∧ Fits R c w v := by
  classical
  let I := {p : ℝ × Point n // Q p.1 p.2 ⊆ Q R c}
  let U (i : I) := Q i.val.1 i.val.2
  let lo (i : I) := essInf w (measureOn (U i))
  let hi (i : I) := essSup w (measureOn (U i))
  let T (i : I) (z : Point n) := z ∈ upToTop i.val.1 i.val.2 ∧
    (z.1 < i.val.2.1 ∨ i.val.2.1 = c.1)
  let ok (z : Point n) (t : ℝ) := ∀ i, T i z → t ∈ Icc (lo i) (hi i)
  have ho (i : I) : IsOpen (U i) := isOpen_Ioo.prod Metric.isOpen_ball
  have hb (i : I) : ∀ᵐ z ∂volume, z ∈ U i → w z ∈ Icc (lo i) (hi i) :=
    (ae_restrict_iff' (ho i).measurableSet).mp (extremes
      (hw.mono_measure (show measureOn (U i) ≤ measureOn (Q R c) from
        Measure.restrict_mono i.property le_rfl)))
  have good : ∀ᵐ z ∂measureOn (Q R c), ok z (w z) := by
    let bad (i : I) := U i ×ˢ (Icc (lo i) (hi i))ᶜ
    obtain ⟨s,hs,hcov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, bad i)).elim_countable_subcover
      bad (fun i => (ho i).prod isClosed_Icc.isOpen_compl) (Subset.refl _)
    have ha : ∀ᵐ z ∂volume, ∀ i ∈ s, z ∈ U i → w z ∈ Icc (lo i) (hi i) :=
      (ae_ball_iff hs).mpr fun i _ => hb i
    apply (ae_restrict_iff' (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)).mpr
    filter_upwards [ha] with z hz hq i hi'
    by_contra hbad
    have hu : z ∈ U i := ⟨⟨hi'.1.1.1,hi'.2.elim id (fun e => e.symm ▸ hq.1.2)⟩,hi'.1.2⟩
    obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.mp (hcov (mem_iUnion.mpr
      ⟨i,show (z,w z) ∈ bad i from ⟨hu,hbad⟩⟩))
    exact hmem.2 (hz j hj hmem.1)
  have compat (z : Point n) (i j : I) (hi' : T i z) (hj : T j z) : lo i ≤ hi j := by
    obtain ⟨t,ht,hz⟩ := exists_between (max_lt hi'.1.1.1 hj.1.1.1)
    have hp : 0 < volume (U i ∩ U j) := ((ho i).inter (ho j)).measure_pos _
      ⟨(t,z.2),⟨⟨(max_lt_iff.mp ht).1,hz.trans_le hi'.1.1.2⟩,hi'.1.2⟩,
        ⟨(max_lt_iff.mp ht).2,hz.trans_le hj.1.1.2⟩,hj.1.2⟩
    have : (ae (volume.restrict (U i ∩ U j))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
    obtain ⟨x,⟨hx,hy⟩,hxy⟩ := ((ae_restrict_mem ((ho i).inter (ho j)).measurableSet).and
      (ae_restrict_of_ae ((hb i).and (hb j)))).exists
    exact (hxy.1 hx).1.trans (hxy.2 hy).2
  let v (z : Point n) := if ok z (w z) then w z else sSup (lo '' {i | T i z})
  refine ⟨v,good.mono (fun z hz => if_pos hz),?_⟩
  intro s a hsub z hz ht
  let i : I := ⟨(s,a),hsub⟩
  have hi' : T i z := ⟨hz,ht⟩
  change v z ∈ Icc (lo i) (hi i)
  unfold v
  split
  · rename_i h
    exact h i hi'
  · have hmem : lo i ∈ lo '' {j | T j z} := ⟨i,hi',rfl⟩
    have hub : ∀ b ∈ lo '' {j | T j z}, b ≤ hi i := by
      rintro _ ⟨j,hj,rfl⟩
      exact compat z j i hj hi'
    exact ⟨le_csSup ⟨hi i,fun _ => hub _⟩ hmem,csSup_le ⟨_,hmem⟩ hub⟩

lemma diff_le {v : Scalar n} (hv : Fits R c w v) {s : ℝ} {a x y : Point n}
    (hs : Q s a ⊆ Q R c)
    (hx : x ∈ upToTop s a) (htx : x.1 < a.1 ∨ a.1 = c.1)
    (hy : y ∈ upToTop s a) (hty : y.1 < a.1 ∨ a.1 = c.1) :
    |v x - v y| ≤ oscillation (Q s a) w := by
  obtain ⟨h₁,h₂⟩ := hv s a hs x hx htx
  obtain ⟨h₃,h₄⟩ := hv s a hs y hy hty
  unfold oscillation
  exact abs_sub_le_iff.mpr ⟨sub_le_sub h₂ h₃,sub_le_sub h₄ h₁⟩

lemma enclose {x y : Point n} (hr : 0 < r) (hrR : r < R)
    (hx : x ∈ upToTop r c) (hy : y ∈ upToTop r c) (hne : x ≠ y) :
    0 < parabolicDist x y ∧ ∃ a : Point n, Q (R-r) a ⊆ Q R c ∧
      x ∈ upToTop (2*parabolicDist x y) a ∧ (x.1 < a.1 ∨ a.1 = c.1) ∧
      y ∈ upToTop (2*parabolicDist x y) a ∧ (y.1 < a.1 ∨ a.1 = c.1) := by
  let p := parabolicDist x y
  have hs : Real.sqrt (dist x.1 y.1) ≤ p := le_max_left _ _
  have hd : dist x.2 y.2 ≤ p := le_max_right _ _
  have hp : 0 < p := by
    by_contra! h
    apply hne
    exact Prod.ext (dist_le_zero.mp (by
      by_contra! h'
      exact (not_lt_of_ge (hs.trans h)) (Real.sqrt_pos.mpr h')))
      (dist_le_zero.mp (hd.trans h))
  have htime : dist x.1 y.1 ≤ p^2 := (Real.sqrt_le_iff.mp hs).2
  rw [Real.dist_eq,abs_le] at htime
  let t := min c.1 (max x.1 y.1 + p^2)
  have htc : t ≤ c.1 := min_le_left _ _
  have htm : t ≤ max x.1 y.1 + p^2 := min_le_right _ _
  have ht : max x.1 y.1 ≤ t :=
    le_min (max_le hx.1.2 hy.1.2) (le_add_of_nonneg_right (sq_nonneg _))
  have htx := (le_max_left _ _).trans ht
  have hty := (le_max_right _ _).trans ht
  have htop : max x.1 y.1 < t ∨ t = c.1 := by
    rcases htc.eq_or_lt with e|e
    · exact .inr e
    exact .inl (lt_min (ht.trans_lt e) (lt_add_of_pos_right _ (sq_pos_of_pos hp)))
  refine ⟨hp,(t,x.2),?_,⟨⟨?_,htx⟩,Metric.mem_ball_self (by positivity)⟩,
    htop.imp_left (fun h => (max_lt_iff.mp h).1),⟨⟨?_,hty⟩,?_⟩,
    htop.imp_left (fun h => (max_lt_iff.mp h).2)⟩
  · intro z hz
    have h1 : t - (R-r)^2 < z.1 := hz.1.1
    have h2 : dist z.2 x.2 < R-r := hz.2
    have h3 : dist x.2 c.2 < r := hx.2
    exact ⟨⟨by nlinarith [hx.1.1],hz.1.2.trans_le htc⟩,
      Metric.mem_ball.mpr (by linarith [dist_triangle z.2 x.2 c.2])⟩
  · change t - (2*p)^2 < x.1
    rcases max_choice x.1 y.1 with h|h <;> rw [h] at htm <;>
      nlinarith [htime.1,sq_pos_of_pos hp]
  · change t - (2*p)^2 < y.1
    rcases max_choice x.1 y.1 with h|h <;> rw [h] at htm <;>
      nlinarith [htime.2,sq_pos_of_pos hp]
  · change dist y.2 x.2 < 2*p
    rw [dist_comm]
    linarith

lemma pointwise {α C : ℝ} {v : Scalar n} (ha : 0 < α) (hC : 1 ≤ C)
    (dec : Decay n l L D α C) (hR : 0 < R) (hd : R*d ≤ D)
    (hw : WeakSolution (Q R c) l L d F A B f w) (hv : Fits R c w v)
    (hr : 0 < r) (hrR : r < R) (x : Point n) (hx : x ∈ upToTop r c)
    (y : Point n) (hy : y ∈ upToTop r c) :
    |v x - v y| ≤ C * 2^α * (parabolicDist x y / (R-r))^α *
      (oscillation (Q R c) w + R^2*F) := by
  have hF := hw.2.1.1
  have ho := nonnegOsc hw.2.2.1 hR
  have hg := sub_pos.mpr hrR
  have hc : 0 < C := by linarith
  by_cases hxy : x = y
  · subst y
    simp [parabolicDist,Real.zero_rpow ha.ne']
  obtain ⟨hp,a,hs,hx',htx,hy',hty⟩ := enclose hr hrR hx hy hxy
  rw [mul_assoc C,← Real.mul_rpow (by norm_num) (by positivity),← mul_div_assoc]
  rcases le_total (2*parabolicDist x y) (R-r) with h|h
  · have hu := restrictSolution hw hs
    have hle : R-r ≤ R := by linarith
    have hD := (mul_le_mul_of_nonneg_right hle hw.1.2.2.1).trans hd
    refine (diff_le hv ((nested a (by positivity) h).trans hs) hx' htx hy' hty).trans
      ((dec hg hD hu _ (by positivity) h).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (oscMono hw.2.2.1 hg hs)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hle 2) hF)) (by positivity)
  · have sub : upToTop r c ⊆ upToTop R c := by
      intro z hz
      exact ⟨⟨by nlinarith [hz.1.1],hz.1.2⟩,Metric.ball_subset_ball hrR.le hz.2⟩
    have h1 := diff_le hv (Subset.refl (Q R c)) (sub hx) (.inr rfl) (sub hy) (.inr rfl)
    refine h1.trans ((le_add_of_nonneg_right (show 0 ≤ R^2*F by positivity)).trans ?_)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow ((one_le_div hg).mpr h) ha.le))

lemma continuous_of_estimate {v : Scalar n} {S : Set (Point n)} {C α M g : ℝ}
    (ha : 0 < α) (hg : 0 < g)
    (h : ∀ x ∈ S, ∀ y ∈ S, |v x - v y| ≤ C * (parabolicDist x y / g)^α * M) :
    ContinuousOn v S := by
  intro y hy
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun x : Point n => C * (parabolicDist x y / g)^α * M) := by
    unfold parabolicDist
    fun_prop (disch := first | positivity | exact Or.inr ha.le)
  have ht := hc.continuousWithinAt (x := y) (s := S)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun x => C * (parabolicDist x y / g)^α * M)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.dist_eq]
    exact h x hx y hy
  · simpa [parabolicDist,Real.zero_rpow ha.ne'] using ht.tendsto

end Backward
open Backward

theorem backwardHolder : Specs.IndexGeometry.GEO12.backwardHolder := by
  intro n l L D hl hL hD
  obtain ⟨α,hα,C,hC,dec⟩ := getDecay n hl hL hD
  have hc : 0 < C := by linarith
  refine ⟨α,hα,C * 2^α,by positivity,?_⟩
  intro R c d F A B f w hR hd hw
  constructor
  · intro r hr hrR
    have ho := nonnegOsc hw.2.2.1 hR
    have hF := hw.2.1.1
    refine (dec hR hd hw r hr hrR).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (Real.one_le_rpow (by norm_num) hα.1.le))
      (by positivity)) (by positivity)
  obtain ⟨v,he,hv⟩ := representative hw.2.2.1
  refine ⟨v,he,?_⟩
  intro r hr hrR
  have h := pointwise hα.1 hC dec hR hd hw hv hr hrR
  exact ⟨continuous_of_estimate hα.1 (sub_pos.mpr hrR) h,h⟩

end IndexGeometry.GEO12
