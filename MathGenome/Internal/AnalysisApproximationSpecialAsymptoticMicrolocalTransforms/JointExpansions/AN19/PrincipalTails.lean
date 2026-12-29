import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalSlice
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal.Tails
open Conversion Mixed.Localization
set_option maxHeartbeats 800000
variable {i k N : ℕ} {U : Opens (Base i k)} {χ : TestFunction U ℂ ⊤}
  {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
  {Q : Base i k → Space i k N}

abbrev Patch (i k N : ℕ) := (Base i k × (E k × E N)) × ℝ

def phase (φ : Space i k N → ℝ) (Q : Base i k → Space i k N) (z : Patch i k N) :=
  z.2 * φ (slicePoint z.1.1.1 z.1.2) -
    (1-z.2) * (inner ℝ z.1.2.1 z.1.1.2 + generating Q z.1.1)

def rescale (z : Patch i k N) := (z.1.1, z.1.2.1, (z.2 / (1-z.2)) • z.1.2.2)

lemma critical (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {p : Base i k} {u : E k × E N} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ W) (hu : slicePoint p.1 u ∈ Ω)
    (hz : fderiv ℝ (fun v => phase φ Q ((p,v),t)) u = 0) :
    t ∈ Set.Ioo (0:ℝ) 1 ∧ rescale ((p,u),t) = (p,center Q p) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    let L := (InnerProductSpace.toDual ℝ (E k) p.2).comp (ContinuousLinearMap.fst ℝ (E k) (E N))
    have hd : HasFDerivAt (fun v => phase φ Q ((p,v),0)) (-L) u := by
      apply (L.hasFDerivAt.add_const (generating Q p)).neg.congr_of_eventuallyEq
      filter_upwards with v
      simp [phase,L,real_inner_comm]
    rw [hd.fderiv,neg_eq_zero] at hz
    have he : inner ℝ p.2 p.2 = 0 := DFunLike.congr_fun hz (p.2,0)
    exact ((hc.1.2 _ hp).1 (inner_self_eq_zero.mp he)).elim
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    obtain ⟨c,hc0,hb⟩ := sep hc hφ isCompact_singleton (Set.singleton_subset_iff.mpr hu)
    specialize hb p.1 u rfl
    simp only [phase,one_mul,sub_self,zero_mul,sub_zero] at hz
    rw [show fderiv ℝ (φ ∘ slicePoint p.1) u = 0 from hz,norm_zero] at hb
    exact (hc0.not_ge hb).elim
  let r := (1-t)/t
  have hr : 0 < r := div_pos (by linarith) h
  have eq : (fun v => phase φ Q ((p,v),t)) =
      fun v => t * slicePhase φ (dilate p r) v - (1-t) * generating Q p := by
    funext v
    simp only [phase,slicePhase,dilate,real_inner_smul_right,r]
    field_simp
    ring
  rw [eq,fderiv_sub_const] at hz
  let := invertibleOfNonzero h.ne'
  change fderiv ℝ (t • slicePhase φ (dilate p r)) u = 0 at hz
  rw [fderiv_const_smul_of_invertible] at hz
  have he := ((st hc hφ (p := dilate p r) hu).mp
    ((smul_eq_zero.mp hz).resolve_left h.ne')).2
  rw [(sc hc hφ hp hr).1] at he
  have hy : (Q p).1.2 = u.1 := congrArg (fun q => q.1.2) he
  have hw : r • (Q p).2 = u.2 := congrArg Prod.snd he
  refine ⟨⟨h,h'⟩,?_⟩
  simp only [rescale,center,hy,← hw,← show r⁻¹ = t/(1-t) by simp [r], inv_smul_smul₀ hr.ne']

def domain (Ω : Set (Space i k N)) (W : Set (Base i k)) :=
  {z : Patch i k N | z.1.1 ∈ W ∧ slicePoint z.1.1.1 z.1.2 ∈ Ω}

lemma smooth (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ) :
    ContDiffOn ℝ ∞ (phase φ Q) (domain Ω W) := by
  have hp : ContDiffOn ℝ ∞ (fun z : Patch i k N => z.1.1) (domain Ω W) :=
    contDiffOn_fst.fst
  have hh := hc.2.1.comp hp (fun _ hz => hz.1)
  have he := hφ.1.2.1.comp (s := domain Ω W)
    ((hp.fst.prodMk contDiffOn_fst.snd.fst).prodMk contDiffOn_fst.snd.snd) (fun _ hz => hz.2)
  exact (contDiffOn_snd.mul he).sub ((contDiffOn_const.sub contDiffOn_snd).mul
    ((contDiffOn_fst.snd.fst.inner ℝ hp.snd).add (hh.fst.snd.inner ℝ hp.snd).neg))

def slope (φ : Space i k N → ℝ) (Q : Base i k → Space i k N) (z : Patch i k N) :=
  ‖fderiv ℝ (fun v => phase φ Q ((z.1.1,v),z.2)) z.1.2‖

lemma lower (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {D : Set (Patch i k N)} (hk : IsCompact D) (hs : D ⊆ domain Ω W)
    (ht : ∀ z ∈ D, z.2 ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ z ∈ D, z.2 ∈ Set.Ioo (0:ℝ) 1 → rescale z ≠ (z.1.1,center Q z.1.1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ slope φ Q z := by
  apply hk.exists_forall_le'
  · intro z hz
    have ho : IsOpen (domain Ω W) := (hc.1.1.preimage continuous_fst.fst).inter
      (hφ.1.1.1.preimage ((continuous_fst.fst.fst.prodMk continuous_fst.snd.fst).prodMk
        continuous_fst.snd.snd))
    apply ContinuousAt.continuousWithinAt
    unfold slope
    apply ContinuousAt.norm
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.snd (by simp)
    exact ((smooth hc hφ).contDiffAt (ho.mem_nhds (hs hz))).comp (z,z.1.2)
      (f := fun w : Patch i k N × (E k × E N) => ((w.1.1.1,w.2),w.1.2))
      ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  · rintro ⟨⟨p,u⟩,t⟩ hz
    apply norm_pos_iff.mpr
    intro he
    obtain ⟨h,e⟩ := critical sc sep st hc hφ (ht _ hz) (hs hz).1 (hs hz).2 he
    exact ha _ hz h e

open private Family Family.mk Amp Amp.mk Sep osc oscData allJets absorb Estimates
  series rapidSum from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
open private jets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def shellTerm (φ : Space i k N → ℝ) (Q : Base i k → Space i k N)
    (g : ℝ → Patch i k N → ℂ) (s L R : ℝ) :=
  (L ^ s : ℝ) • osc (volume.prod volume) (phase φ Q) (g L) (L/(L+R)) (L+R)

abbrev Scales := {z : ℝ × ℝ // 1 ≤ z.1 ∧ 1 ≤ z.2}

section
variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
private lemma sumAux (ν : Measure X) [ν.IsAddHaarMeasure]
    {B D O : Set ((P × X) × ℝ)} {Φ : (P × X) × ℝ → ℝ} {g : ℝ → (P × X) × ℝ → ℂ}
    (H : Family B D O Φ (fun i : Scales => i.val.1/(i.val.1+i.val.2))
      (fun i => i.val.1+i.val.2))
    (A : Amp B D O (fun i : Scales => g i.val.1))
    (S : Sep B Φ (fun i : Scales => i.val.1/(i.val.1+i.val.2))) (s : ℝ) :
    let F := fun l r : ℝ => (l ^ s : ℝ) • osc ν Φ (g l) (l/(l+r)) (l+r)
    let G := fun R p => ∑' n : ℕ, F (2^n) R p
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (2^n) R p)) ∧
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (G R)) ∧ ∀ t j, JetBound Set.univ G t j := by
  intro F G
  have he : Estimates (F) 1 True := by
    intro j M
    obtain ⟨n,hn⟩ := exists_nat_gt s
    obtain ⟨C,hC,hb'⟩ := allJets ν H A S j (M+n)
    refine ⟨C,hC,fun l r hl hr _ p => ?_⟩
    let i : Scales := ⟨(l,r),hl,hr⟩
    exact absorb (L := l) (R := r) (μ := s) (oscData ν H A i).1 hl hr hC hn.le (hb' i p)
  have hf (l r : ℝ) (hl : 1 ≤ l) (hr : 1 ≤ r) :
      ContDiff ℝ ∞ (F l r) ∧ HasCompactSupport (F l r) := by
    obtain ⟨hd,hk'⟩ := oscData ν H A ⟨(l,r),hl,hr⟩
    refine ⟨hd.const_smul (l ^ s : ℝ),HasCompactSupport.intro hk' ?_⟩
    intro x hx
    exact congrArg ((l ^ s : ℝ) • ·) (image_eq_zero_of_notMem_tsupport hx) |>.trans (smul_zero _)
  refine ⟨?_,fun r hr => (series zero_lt_one he hf r hr).1,fun t j => ?_⟩
  · intro r hr p
    exact ((continuousMultilinearCurryFin0 ℝ P ℂ).toContinuousLinearEquiv.toContinuousLinearMap.hasSum ((series zero_lt_one he hf r hr).2 0 p)).summable
  obtain ⟨M,hM⟩ := exists_nat_gt (-t)
  obtain ⟨C,hC,h⟩ := rapidSum zero_lt_one he hf trivial j M
  refine ⟨C,hC,fun r hr p _ => (h r hr p).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [← Real.rpow_natCast,← Real.rpow_neg (zero_le_one.trans hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

private lemma sumOn (ν : Measure X) [ν.IsAddHaarMeasure]
    {D O : Set ((P × X) × ℝ)} {Φ : (P × X) × ℝ → ℝ} {g : ℝ → (P × X) × ℝ → ℂ}
    (hk : IsCompact D) (ho : IsOpen O) (hs : D ⊆ O) (hd : ContDiffOn ℝ ∞ Φ O)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤
      ‖fderiv ℝ (fun v => Φ ((z.1.1,v),z.2)) z.1.2‖)
    (hsupp : ∀ L : ℝ, 1 ≤ L → ∀ z ∈ tsupport (g L), z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D)
    (hg : ∀ L : ℝ, 1 ≤ L → ContDiffOn ℝ ∞ (g L) O)
    (hb : ∀ n, jets D n (fun i : Scales => g i.val.1)) (s : ℝ) :
    let F := fun l r : ℝ => (l ^ s : ℝ) • osc ν Φ (g l) (l/(l+r)) (l+r)
    let G := fun R p => ∑' n : ℕ, F (2^n) R p
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (2^n) R p)) ∧
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (G R)) ∧ ∀ t j, JetBound Set.univ G t j := by
  let L : Scales → ℝ := fun i => i.val.1
  let R : Scales → ℝ := fun i => i.val.2
  let T := fun i => L i / (L i + R i)
  let B := {z : (P × X) × ℝ | z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D}
  have mem (i : Scales) (z) (hz : (z,T i) ∈ B) : (z,T i) ∈ D := by
    have hl : 0 < L i := zero_lt_one.trans_le i.property.1
    have hr : 0 < R i := zero_lt_one.trans_le i.property.2
    apply hz
    change L i / (L i + R i) ∈ Set.Icc (0:ℝ) 1
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have H : Family B D O Φ T (fun i => L i + R i) :=
    Family.mk hk ho hs hd mem (fun i => by
      exact i.property.1.trans (le_add_of_nonneg_right (zero_le_one.trans i.property.2)))
  have A : Amp B D O (fun i : Scales => g (L i)) :=
    Amp.mk (fun i z hz => hsupp _ i.property.1 z hz) (fun i => hg _ i.property.1) hb
  obtain ⟨c,hc0,hc'⟩ := hlower
  have S : Sep B Φ T := ⟨c,hc0,fun i p u hu => hc' _ (mem i (p,u) hu)⟩
  exact sumAux ν (g := g) H A S s

abbrev Small := {z : ℝ × ℝ // 0 < z.1 ∧ z.1 ≤ 1 ∧ 1 ≤ z.2}

def smallScale (n : ℕ) := ((2:ℝ)⁻¹)^(n+1)

private lemma lowAux (ν : Measure X) [ν.IsAddHaarMeasure]
    {B D O : Set ((P × X) × ℝ)} {Φ : (P × X) × ℝ → ℝ} {g : ℝ → (P × X) × ℝ → ℂ}
    (H : Family B D O Φ (fun i : Small => i.val.1/(i.val.1+i.val.2))
      (fun i => i.val.1+i.val.2))
    (A : Amp B D O (fun i : Small => g i.val.1))
    (S : Sep B Φ (fun i : Small => i.val.1/(i.val.1+i.val.2))) {s : ℝ} (hs : 1 ≤ s) :
    let F := fun l r : ℝ => (l ^ s : ℝ) • osc ν Φ (g l) (l/(l+r)) (l+r)
    let G := fun R p => ∑' n : ℕ, F (smallScale n) R p
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (smallScale n) R p)) ∧
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (G R)) ∧ ∀ t j, JetBound Set.univ G t j := by
  intro F G
  have hm (n : ℕ) : 0 < smallScale n ∧ smallScale n ≤ 1 := by
    unfold smallScale
    exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hd (R : ℝ) (hr : 1 ≤ R) (n : ℕ) : ContDiff ℝ ∞ (F (smallScale n) R) :=
    (oscData ν H A ⟨(smallScale n,R),(hm n).1,(hm n).2,hr⟩).1.const_smul (smallScale n ^ s : ℝ)
  have hb (j M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ n p,
      jetNorm j (F (smallScale n) R) p ≤ C * (R^M)⁻¹ * ((2:ℝ)⁻¹)^n := by
    obtain ⟨C,hC,h⟩ := allJets ν H A S j M
    refine ⟨C,hC,fun r hr n p => ?_⟩
    let i : Small := ⟨(smallScale n,r),(hm n).1,(hm n).2,hr⟩
    have hp := zero_lt_one.trans_le hr
    have hl := (hm n).1
    have he : smallScale n ^ s ≤ ((2:ℝ)⁻¹)^n := by
      apply (Real.rpow_le_rpow_of_exponent_ge hl (hm n).2 hs).trans
      rw [Real.rpow_one,smallScale,pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    unfold jetNorm F
    rw [iteratedFDeriv_const_smul_apply ((oscData ν H A i).1.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (by positivity),mul_comm (C * _)]
    apply mul_le_mul he _ (norm_nonneg _) (by positivity)
    apply (h i p).trans
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left hl.le) M)) hC
  have result (r : ℝ) (hr : 1 ≤ r) : ContDiff ℝ ∞ (G r) ∧
      ∀ j p, HasSum (fun n => iteratedFDeriv ℝ j (F (smallScale n) r) p)
        (iteratedFDeriv ℝ j (G r) p) := by
    choose C _ h using fun j => hb j 0
    let v := fun j n => C j * (r^0)⁻¹ * ((2:ℝ)⁻¹)^(n : ℕ)
    have hv (j : ℕ) := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).mul_left (C j * (r^0)⁻¹)
    have hsum (j : ℕ) (_ : (j : ℕ∞) ≤ ⊤) : Summable (v j) := hv j
    have bound (j n : ℕ) (x : P) (_ : (j : ℕ∞) ≤ ⊤) :
        ‖iteratedFDeriv ℝ j (F (smallScale n) r) x‖ ≤ v j n := h j r hr n x
    refine ⟨contDiff_tsum (hd r hr) hsum bound,fun j p => ?_⟩
    unfold G
    rw [iteratedFDeriv_tsum_apply (hd r hr) hsum bound le_top]
    exact (Summable.of_norm_bounded (hv j) (fun n => h j r hr n p)).hasSum
  refine ⟨?_,fun r hr => (result r hr).1,fun t j => ?_⟩
  · intro r hr p
    exact ((continuousMultilinearCurryFin0 ℝ P ℂ).toContinuousLinearEquiv.toContinuousLinearMap.hasSum ((result r hr).2 0 p)).summable
  obtain ⟨M,hM⟩ := exists_nat_gt (-t)
  obtain ⟨C,hC,h⟩ := hb j M
  refine ⟨C*2,by positivity,fun r hr p _ => ?_⟩
  have geo := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).mul_left (C * (r^M)⁻¹)
  rw [show C * (r^M)⁻¹ * (1-(2:ℝ)⁻¹)⁻¹ = C * 2 * (r^M)⁻¹ by ring] at geo
  apply (((result r hr).2 j p).norm_le_of_bounded geo (fun n => h r hr n p)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_neg (zero_le_one.trans hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

private lemma lowOn (ν : Measure X) [ν.IsAddHaarMeasure]
    {D O : Set ((P × X) × ℝ)} {Φ : (P × X) × ℝ → ℝ} {g : ℝ → (P × X) × ℝ → ℂ}
    (hk : IsCompact D) (ho : IsOpen O) (hs : D ⊆ O) (hd : ContDiffOn ℝ ∞ Φ O)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤
      ‖fderiv ℝ (fun v => Φ ((z.1.1,v),z.2)) z.1.2‖)
    (hsupp : ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ z ∈ tsupport (g L), z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D)
    (hg : ∀ L : ℝ, 0 < L → L ≤ 1 → ContDiffOn ℝ ∞ (g L) O)
    (hb : ∀ n, jets D n (fun i : Small => g i.val.1)) {s : ℝ} (horder : 1 ≤ s) :
    let F := fun l r : ℝ => (l ^ s : ℝ) • osc ν Φ (g l) (l/(l+r)) (l+r)
    let G := fun R p => ∑' n : ℕ, F (smallScale n) R p
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (smallScale n) R p)) ∧
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (G R)) ∧ ∀ t j, JetBound Set.univ G t j := by
  let L : Small → ℝ := fun i => i.val.1
  let R : Small → ℝ := fun i => i.val.2
  let T := fun i => L i / (L i + R i)
  let B := {z : (P × X) × ℝ | z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D}
  have mem (i : Small) (z) (hz : (z,T i) ∈ B) : (z,T i) ∈ D := by
    have hl : 0 < L i := i.property.1
    have hr : 0 < R i := zero_lt_one.trans_le i.property.2.2
    apply hz
    change L i / (L i + R i) ∈ Set.Icc (0:ℝ) 1
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have H : Family B D O Φ T (fun i => L i + R i) :=
    Family.mk hk ho hs hd mem (fun i => by
      exact i.property.2.2.trans (le_add_of_nonneg_left i.property.1.le))
  have A : Amp B D O (fun i : Small => g (L i)) :=
    Amp.mk (fun i z hz => hsupp _ i.property.1 i.property.2.1 z hz) (fun i => hg _ i.property.1 i.property.2.1) hb
  obtain ⟨c,hc0,hc'⟩ := hlower
  have S : Sep B Φ T := ⟨c,hc0,fun i p u hu => hc' _ (mem i (p,u) hu)⟩
  exact lowAux ν (g := g) H A S horder

end

lemma sumHigh (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {D : Set (Patch i k N)} (hk : IsCompact D) (hs : D ⊆ domain Ω W)
    (ht : ∀ z ∈ D, z.2 ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ z ∈ D, z.2 ∈ Set.Ioo (0:ℝ) 1 → rescale z ≠ (z.1.1,center Q z.1.1))
    {g : ℝ → Patch i k N → ℂ}
    (hsupp : ∀ L : ℝ, 1 ≤ L → ∀ z ∈ tsupport (g L), z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D)
    (hg : ∀ L : ℝ, 1 ≤ L → ContDiffOn ℝ ∞ (g L) (domain Ω W))
    (hb : ∀ n, jets D n (fun i : Scales => g i.val.1)) (s : ℝ) :
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => shellTerm φ Q g s (2^n) R p)) ∧
    let F := fun R p => ∑' n : ℕ, shellTerm φ Q g s (2^n) R p
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R)) ∧
    ∀ t j, JetBound Set.univ F t j := by
  have ho : IsOpen (domain Ω W) := (hc.1.1.preimage continuous_fst.fst).inter
    (hφ.1.1.1.preimage ((continuous_fst.fst.fst.prodMk continuous_fst.snd.fst).prodMk
      continuous_fst.snd.snd))
  unfold shellTerm
  exact sumOn (volume.prod volume) (g := g) hk ho hs (smooth hc hφ)
    (lower sc sep st hc hφ hk hs ht ha) hsupp hg hb s

lemma sumLow (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {D : Set (Patch i k N)} (hk : IsCompact D) (hs : D ⊆ domain Ω W)
    (ht : ∀ z ∈ D, z.2 ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ z ∈ D, z.2 ∈ Set.Ioo (0:ℝ) 1 → rescale z ≠ (z.1.1,center Q z.1.1))
    {g : ℝ → Patch i k N → ℂ}
    (hsupp : ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ z ∈ tsupport (g L), z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D)
    (hg : ∀ L : ℝ, 0 < L → L ≤ 1 → ContDiffOn ℝ ∞ (g L) (domain Ω W))
    (hb : ∀ n, jets D n (fun i : Small => g i.val.1)) {s : ℝ} (horder : 1 ≤ s) :
    (∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => shellTerm φ Q g s (smallScale n) R p)) ∧
    let F := fun R p => ∑' n : ℕ, shellTerm φ Q g s (smallScale n) R p
    (∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R)) ∧
    ∀ t j, JetBound Set.univ F t j := by
  have ho : IsOpen (domain Ω W) := (hc.1.1.preimage continuous_fst.fst).inter
    (hφ.1.1.1.preimage ((continuous_fst.fst.fst.prodMk continuous_fst.snd.fst).prodMk
      continuous_fst.snd.snd))
  unfold shellTerm
  exact lowOn (volume.prod volume) (g := g) hk ho hs (smooth hc hφ)
    (lower sc sep st hc hφ hk hs ht ha) hsupp hg hb horder

open Module in
lemma bump {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ f : X → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ V ∧
      ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨r,hr,h⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp hv
  let c : ContDiffBump (toEuclidean x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f := Complex.ofRealCLM ∘ c ∘ (toEuclidean (E := X))
  have hs : tsupport f ⊆ Euclidean.closedBall x r := by
    rw [tsupport,← Euclidean.closure_ball _ hr.ne']
    apply closure_mono
    intro y hy
    have hy' : toEuclidean y ∈ Function.support c := fun he => hy (by
      simp [f,show c (toEuclidean y) = 0 from he])
    rwa [c.support_eq] at hy'
  refine ⟨f,Complex.ofRealCLM.contDiff.comp (c.contDiff.comp (ContinuousLinearEquiv.contDiff _)),
    Euclidean.isCompact_closedBall.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h,?_⟩
  filter_upwards [(toEuclidean (E := X)).continuous.continuousAt.eventually c.eventuallyEq_one]
    with y hy
  simp [f,show c (toEuclidean y) = 1 from hy]

lemma cutoff (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ) {p} (hp : p ∈ W) :
    ∃ β, Admissible Ω W β ∧ ∀ᶠ z in 𝓝 (p,center Q p), β z = 1 := by
  have ho : IsOpen {z : Base i k × (E k × E N) | z.1 ∈ W ∧ slicePoint z.1.1 z.2 ∈ Ω} :=
    (hc.1.1.preimage continuous_fst).inter (hφ.1.1.1.preimage
      ((continuous_fst.fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd))
  have he : slicePoint p.1 (center Q p) = Q p := by
    unfold slicePoint center
    rw [← (hc.2.2.1 p hp).2.1]
  obtain ⟨β,hb,hk,hs,h⟩ := bump (x := (p,center Q p))
    (ho.mem_nhds ⟨hp,show slicePoint p.1 (center Q p) ∈ Ω from he.symm ▸ (hc.2.2.1 p hp).1.1⟩)
  exact ⟨β,⟨hb,hk,hs⟩,h⟩

variable {K : Kernel U} {m : ℝ} {a : Space i k N → ℂ} {ρ : E N → ℂ}

/-- Local smooth representatives of the complementary integrals suffice. -/
lemma assemble (ns : SliceExpected.nearSmooth)
    (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    (h : ∀ p ∈ W, ∀ β, Admissible Ω W β → (∀ᶠ z in 𝓝 (p,center Q p), β z = 1) →
      ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ∃ F : ℝ → Base i k → ℂ,
        (∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R)) ∧ (∀ t j, JetBound V F t j) ∧
        ∀ R, 1 ≤ R → ∀ q ∈ V, amplitude φ a χ ρ (generating Q) (dilate q R) -
          near φ a χ Q β R q = F R q) :
    ContDiffOn ℝ ∞ (amplitude φ a χ ρ (generating Q)) W ∧
    ∀ p ∈ W, ∀ β, Admissible Ω W β → (∀ᶠ z in 𝓝 (p,center Q p), β z = 1) →
      ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ∀ t j,
        JetBound V (fun R q => amplitude φ a χ ρ (generating Q) (dilate q R) -
          near φ a χ Q β R q) t j := by
  constructor
  · intro p hp
    obtain ⟨β,hb,he⟩ := cutoff hc ha.2.1 hp
    obtain ⟨V,ho,hp',_,F,hf,_,eq⟩ := h p hp β hb he
    have hd := (hf 1 le_rfl).contDiffAt (x := p) |>.add
      ((ns hc ha hb (R := 1) le_rfl).contDiffAt (hc.1.1.mem_nhds hp))
    apply ContDiffAt.contDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hp'] with q hq
    simpa [dilate] using sub_eq_iff_eq_add.mp (eq 1 le_rfl q hq)
  · intro p hp β hb he
    obtain ⟨V,ho,hp',hs,F,_,hf,eq⟩ := h p hp β hb he
    refine ⟨V,ho,hp',hs,fun t j => ?_⟩
    obtain ⟨C,hC,hb'⟩ := hf t j
    refine ⟨C,hC,fun R hR q hq => ?_⟩
    have e : (fun x => amplitude φ a χ ρ (generating Q) (dilate x R) -
        near φ a χ Q β R x) =ᶠ[𝓝 q] F R := by
      filter_upwards [ho.mem_nhds hq] with x hx using eq R hR x hx
    unfold jetNorm
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hb' R hR q hq


lemma localize (hc : Chart Ω φ χ W Q) {p} (hp : p ∈ W)
    {β : Base i k × (E k × E N) → ℂ} (he : ∀ᶠ z in 𝓝 (p,center Q p), β z = 1) :
    ∃ b : Base i k → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ W ∧
      (∀ᶠ q in 𝓝 p, b q = 1) ∧
      ∀ q ∈ tsupport b, ∀ᶠ z in 𝓝 (q,center Q q), β z = 1 := by
  have hq := hc.2.1.continuousOn.continuousAt (hc.1.1.mem_nhds hp)
  have ht : ContinuousAt (fun q => (q,center Q q)) p :=
    continuousAt_id.prodMk (hq.fst.snd.prodMk hq.snd)
  obtain ⟨b,hd,hk,hs,h⟩ := bump (inter_mem (hc.1.1.mem_nhds hp)
    (ht.eventually (eventually_eventually_nhds.mpr he)))
  exact ⟨b,hd,hk,fun _ hx => (hs hx).1,h,fun _ hx => (hs hx).2⟩

def off (β : Base i k × (E k × E N) → ℂ) (z : Patch i k N) := 1 - β (rescale z)

lemma off_graph {β : Base i k × (E k × E N) → ℂ} {z : Patch i k N}
    (he : ∀ᶠ w in 𝓝 (z.1.1,center Q z.1.1), β w = 1)
    (hz : z ∈ tsupport (off β)) (ht : z.2 ∈ Set.Ioo (0:ℝ) 1) :
    rescale z ≠ (z.1.1,center Q z.1.1) := by
  intro e
  have h : ContinuousAt (rescale (i := i) (k := k) (N := N)) z := by
    have hn : 1 - z.2 ≠ 0 := (sub_pos.mpr ht.2).ne'
    unfold rescale
    fun_prop (disch := assumption)
  rw [← e] at he
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [h.eventually he] with w hw
  exact sub_eq_zero.mpr hw.symm

lemma off_smooth (hφ : NondegeneratePhase Ω φ)
    {β : Base i k × (E k × E N) → ℂ} (hb : Admissible Ω W β) :
    ContDiffOn ℝ ∞ (off β) (domain Ω W) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : 1 - z.2 = 0
  · obtain ⟨B,hB⟩ := hb.2.1.exists_bound_of_continuousOn
      (continuous_snd.snd.continuousOn : ContinuousOn
        (fun w : Base i k × (E k × E N) => w.2.2) (tsupport β))
    have hw : z.1.2.2 ≠ 0 := (hφ.1.1.2 _ hz.2).1
    have ev : ∀ᶠ y : Patch i k N in 𝓝 z,
        B * |1-y.2| < |y.2| * ‖y.1.2.2‖ := by
      apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      simp [← sub_eq_zero.mp ht,norm_pos_iff,hw]
    apply (contDiffAt_const (c := (1:ℂ))).congr_of_eventuallyEq
    filter_upwards [ev] with y hy
    suffices β (rescale y) = 0 by simp [off,this]
    by_contra hn
    have hm : rescale y ∈ tsupport β := subset_tsupport _ hn
    by_cases ht' : 1-y.2 = 0
    · have hh := (hφ.1.1.2 _ (hb.2.2 hm).2).1
      exact hh (by simp [slicePoint,rescale,ht'])
    have bound := hB (rescale y) hm
    change ‖(y.2/(1-y.2)) • y.1.2.2‖ ≤ B at bound
    rw [norm_smul,Real.norm_eq_abs,abs_div,div_mul_eq_mul_div,
      div_le_iff₀ (abs_pos.mpr ht')] at bound
    exact hy.not_ge bound
  · apply contDiffAt_const.sub
    apply hb.1.contDiffAt.comp z (f := rescale)
    unfold rescale
    fun_prop (disch := assumption)

def readSlice (z : Patch i k N) := slicePoint z.1.1.1 z.1.2

def weight (χ : TestFunction U ℂ ⊤) (b : Base i k → ℂ) (ψ : E N → ℂ)
    (β : Base i k × (E k × E N) → ℂ) (z : Patch i k N) :=
  χ (readSlice z).1 * ψ z.1.2.2 * b z.1.1 * off β z

def input (a : Space i k N → ℂ) (s L : ℝ) (z : Patch i k N) :=
  (L ^ (-s) : ℝ) • a ((readSlice z).1,L • z.1.2.2)

lemma supports (ha : phaseRepresentation U Ω φ m a K)
    {b : Base i k → ℂ} (hk : HasCompactSupport b) (hs : tsupport b ⊆ W)
    {ψ : E N → ℂ} (hψ : Shells.annular ψ)
    {β : Base i k × (E k × E N) → ℂ}
    (he : ∀ q ∈ tsupport b, ∀ᶠ w in 𝓝 (q,center Q q), β w = 1) :
    ∃ D : Set (Patch i k N), IsCompact D ∧ D ⊆ domain Ω W ∧
      (∀ z ∈ D, z.2 ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ z ∈ D, z.2 ∈ Set.Ioo (0:ℝ) 1 → rescale z ≠ (z.1.1,center Q z.1.1)) ∧
      ∀ s L : ℝ, 0 < L → ∀ z ∈ tsupport (input a s L * weight χ b ψ β),
        z.2 ∈ Set.Icc (0:ℝ) 1 → z ∈ D := by
  obtain ⟨J,hJ,hΩ,hdir⟩ := ha.2.2.1
  let scale : Space i k N × E N → Space i k N := fun x => (x.1.1,‖x.2‖ • x.1.2)
  let T := scale '' (J ×ˢ tsupport ψ)
  have hT : IsCompact T := (hJ.prod hψ.2.1).image (by unfold scale; fun_prop)
  have hn : ∀ u ∈ tsupport ψ, u ≠ 0 := by
    rintro _ hu rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hψ.2.2) hu
  have ht : T ⊆ Ω := by
    rintro _ ⟨⟨q,u⟩,⟨hq,hu⟩,rfl⟩
    exact (ha.2.1.1.1.2 q (hΩ hq)).2 _ (norm_pos_iff.mpr (hn u hu))
  let D := {z : Patch i k N | z.1.1 ∈ tsupport b ∧ readSlice z ∈ T ∧
    z ∈ tsupport (off β) ∧ z.2 ∈ Set.Icc (0:ℝ) 1}
  have hd : IsClosed D := ((isClosed_tsupport b).preimage continuous_fst.fst).inter
    ((hT.isClosed.preimage (by unfold readSlice slicePoint; fun_prop)).inter
      ((isClosed_tsupport _).inter (isClosed_Icc.preimage continuous_snd)))
  have hkD : IsCompact D := by
    let G : Space i k N → E k × E N := fun q => (q.1.2,q.2)
    apply ((hk.prod (hT.image (show Continuous G by unfold G; fun_prop))).prod
      isCompact_Icc).of_isClosed_subset hd
    exact fun z hz => ⟨⟨hz.1,⟨readSlice z,hz.2.1,rfl⟩⟩,hz.2.2.2⟩
  refine ⟨D,hkD,fun z hz => ⟨hs hz.1,ht hz.2.1⟩,fun z hz => hz.2.2.2,
    fun z hz => off_graph (he _ hz.1) hz.2.2.1,?_⟩
  intro s L hL z hz hi
  refine ⟨?_,?_,tsupport_mul_subset_right (tsupport_mul_subset_right hz),hi⟩
  · exact tsupport_comp_subset_preimage b (continuous_fst.fst :
      Continuous (fun z : Patch i k N => z.1.1))
      (tsupport_mul_subset_right (tsupport_mul_subset_left (tsupport_mul_subset_right hz)))
  · suffices tsupport (input a s L * weight χ b ψ β) ⊆ readSlice ⁻¹' T from this hz
    apply closure_minimal _ (hT.isClosed.preimage (by unfold readSlice slicePoint; fun_prop))
    intro w hw
    change input a s L w * weight χ b ψ β w ≠ 0 at hw
    have hw' := right_ne_zero_of_mul hw
    unfold weight at hw'
    have hu : w.1.2.2 ∈ tsupport ψ := subset_tsupport _
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw')))
    have hm : ((readSlice w).1,L • w.1.2.2) ∈ tsupport a := by
      apply subset_tsupport
      intro eq
      apply left_ne_zero_of_mul hw
      simp [input,eq]
    refine ⟨(_,w.1.2.2),⟨hdir _ hm (smul_ne_zero hL.ne' (hn _ hu)),hu⟩,?_⟩
    simp only [scale,norm_smul,Real.norm_of_nonneg hL.le,smul_smul]
    rw [mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn _ hu)),
      one_mul,inv_mul_cancel₀ hL.ne',one_smul]
    rfl
open private partialSmooth jets jets.mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private pullJets fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

private lemma partialPull {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {V : Set Y}
    (hv : IsOpen V) {g : Y → ℂ} (hg : ContDiffOn ℝ ∞ g V) (l : List X)
    {x : X} (hx : A x ∈ V) :
    partials l (g ∘ A) x = partials (l.map A) g (A x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : partials l (g ∘ A) =ᶠ[𝓝 x] partials (l.map A) g ∘ A := by
      filter_upwards [A.continuous.continuousAt.eventually (hv.mem_nhds hx)] with y hy
      exact ih hy
    have hd := ((partialSmooth hv hg (l.map A)).contDiffAt (hv.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (partials l (g ∘ A)) x v = fderiv ℝ (partials (l.map A) g) (A x) (A v)
    rw [he.fderiv_eq, (hd.hasFDerivAt.comp x A.hasFDerivAt).fderiv]
    rfl

private lemma symbolPull {d : ℕ} (A : E d ≃L[ℝ] Base i k)
    {μ : ℝ} (ha : phaseSymbol U μ a) :
    phaseSymbol (⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩ : Opens (E d)) μ
      (a ∘ A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))) := by
  let T := (A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))).toContinuousLinearMap
  refine ⟨ha.1.comp T.contDiff.contDiffOn (fun _ h => ⟨h.1,trivial⟩),?_⟩
  intro L hl hk v w
  obtain ⟨C,hC,h⟩ := ha.2 (A '' L) (Set.image_subset_iff.mpr hl)
    (hk.image A.continuous) (v.map A) w
  refine ⟨C,hC,?_⟩
  rintro ⟨x,t⟩ hx
  have e := partialPull T (U.isOpen.prod isOpen_univ) ha.1
    (v.map (fun x => (x,0)) ++ w.map (fun u => (0,u))) (x := (x,t)) ⟨hl hx.1,trivial⟩
  change ‖partials _ (a ∘ T) (x,t)‖ ≤ _
  rw [e]
  simpa [T,List.map_append,List.map_map,Function.comp_def] using
    h (A x,t) ⟨⟨x,hx.1,rfl⟩,trivial⟩

open private affineJet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

lemma highInput {μ : ℝ} (ha : phaseSymbol U μ a) {D : Set (Patch i k N)}
    (hk : IsCompact D) (hs : D ⊆ domain Ω W) (hφ : NondegeneratePhase Ω φ)
    (hu : Ω ⊆ (U : Set _) ×ˢ Set.univ) (n : ℕ) :
    jets D n (fun r : Scales => input a μ r.val.1) := by
  let A : E (i+k) ≃L[ℝ] Base i k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod]; simp [E])
  let T := A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  let V : Opens (E (i+k)) := ⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩
  have ht : phaseSymbol V μ (a ∘ T) := symbolPull A ha
  let B : Patch i k N → E (i+k) × E N := T.symm ∘ readSlice
  have hc : Continuous B := T.symm.continuous.comp (by unfold readSlice slicePoint; fun_prop)
  have hm : B '' D ⊆ (V : Set _) ×ˢ {t | t ≠ 0} := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,(hφ.1.1.2 _ (hs hz).2).1⟩
    change A (A.symm (readSlice z).1) ∈ U
    rw [A.apply_symm_apply]
    exact (hu (hs hz).2).1
  let g := fun (r : Scales) (z : E (i+k) × E N) =>
    (r.val.1 ^ (-μ) : ℝ) • (a ∘ T) (z.1, r.val.1 • z.2)
  have hg (r : Scales) : ContDiffOn ℝ ∞ (g r) ((V : Set _) ×ˢ Set.univ) :=
    (contDiffOn_const (c := (r.val.1 ^ (-μ) : ℝ))).smul (ht.1.comp
      (contDiffOn_fst.prodMk ((contDiffOn_const (c := r.val.1)).smul contDiffOn_snd))
      (fun _ h => ⟨h.1,trivial⟩))
  intro j _
  obtain ⟨C,hC⟩ := Shells.rescaling ht _ hm (hk.image hc) j
  have hmap : Set.MapsTo B D ((V : Set _) ×ˢ Set.univ) :=
    fun q hq => ⟨(hm ⟨q,hq,rfl⟩).1,trivial⟩
  have h := pullJets B hc (fun x y => map_add T.symm (readSlice x) (readSlice y))
    (fun c x => map_smul T.symm c (readSlice x)) (V.isOpen.prod isOpen_univ) hg hmap
    Set.Subset.rfl j (C := C) (fun r q hq => hC _ r.property.1 _ ⟨q,hq,rfl⟩)
  have eg (r : Scales) : g r ∘ B = input a μ r.val.1 := by
    funext z
    simp [g,B,T,input,readSlice,slicePoint]
  simp_rw [eg] at h
  exact h

lemma lowInput {μ : ℝ} (ha : phaseSymbol U μ a) {D : Set (Patch i k N)}
    (hk : IsCompact D) (hs : D ⊆ domain Ω W) (ho : IsOpen (domain Ω W))
    (hu : Ω ⊆ (U : Set _) ×ˢ Set.univ) (n : ℕ) :
    jets D n (fun r : Small => input a 0 r.val.1) := by
  let g := fun z : ℝ × Patch i k N => a ((readSlice z.2).1,z.1 • z.2.1.2.2)
  let O := (Set.univ : Set ℝ) ×ˢ domain Ω W
  have hop : IsOpen O := isOpen_univ.prod ho
  have hsub : Set.Icc (0:ℝ) 1 ×ˢ D ⊆ O := fun _ h => ⟨trivial,hs h.2⟩
  have hg : ContDiffOn ℝ ∞ g O := by
    apply ha.1.comp (f := fun z : ℝ × Patch i k N => ((readSlice z.2).1,z.1 • z.2.1.2.2))
    · unfold readSlice slicePoint; fun_prop
    · exact fun _ h => ⟨(hu h.2.2).1,trivial⟩
  let A := ContinuousLinearMap.inr ℝ ℝ (Patch i k N)
  intro j hj
  obtain ⟨C,hC,h⟩ := fixedJets (ι := Unit) (isCompact_Icc.prod hk) hop hsub hg n j hj
  refine ⟨C * ‖A‖^j,by positivity,fun r z hz => ?_⟩
  have e : input a 0 r.val.1 = fun z => g ((r.val.1,0) + A z) := by
    funext w
    simp [input,g,A]
  have hm : (r.val.1,0) + A z ∈ Set.Icc (0:ℝ) 1 ×ˢ D := by
    simpa [A] using Set.mk_mem_prod (show r.val.1 ∈ Set.Icc (0:ℝ) 1 from
      ⟨r.property.1.le,r.property.2.1⟩) hz
  dsimp only
  rw [e]
  exact (affineJet A _ hop hg (hsub hm) j).trans
    (mul_le_mul_of_nonneg_right (h () _ hm) (by positivity))


def piece (φ : Space i k N → ℝ) (a : Space i k N → ℂ) (Q : Base i k → Space i k N)
    (χ : TestFunction U ℂ ⊤) (b : Base i k → ℂ) (ψ : E N → ℂ)
    (β : Base i k × (E k × E N) → ℂ) :=
  shellTerm φ Q (fun L => input a 0 L * weight χ b ψ β) N

open private wave from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

lemma factor {b : Base i k → ℂ} {ψ : E N → ℂ}
    {β : Base i k × (E k × E N) → ℂ} (μ : ℝ) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    piece φ a Q χ b ψ β L R =
      shellTerm φ Q (fun l => input a μ l * weight χ b ψ β) (μ+N) L R := by
  funext p
  unfold piece shellTerm osc
  rw [Pi.smul_apply,Pi.smul_apply,← integral_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [wave,Pi.mul_apply,input,neg_zero,Real.rpow_zero,one_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Real.rpow_add hL]
  rw [show μ + (N:ℝ) + -μ = N by ring]

def Rapid {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : ℝ → X → ℂ) :=
  (∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R)) ∧ ∀ t j, JetBound Set.univ F t j

lemma both (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q)
    (ha : phaseRepresentation U Ω φ m a K) (hN : 1 ≤ N)
    {b : Base i k → ℂ} (hd : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ W)
    {ψ : E N → ℂ} (hψ : Shells.annular ψ)
    {β : Base i k × (E k × E N) → ℂ} (hb : Admissible Ω W β)
    (he : ∀ q ∈ tsupport b, ∀ᶠ w in 𝓝 (q,center Q q), β w = 1) :
    let F := piece φ a Q χ b ψ β
    ((∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (2^n) R p)) ∧
    Rapid (fun R p => ∑' n : ℕ, F (2^n) R p)) ∧
    ((∀ R, 1 ≤ R → ∀ p, Summable (fun n : ℕ => F (smallScale n) R p)) ∧
    Rapid (fun R p => ∑' n : ℕ, F (smallScale n) R p)) := by
  obtain ⟨D,hD,hsub,ht,haw,hsupp⟩ := supports (χ := χ) ha hk hs hψ he
  have ho : IsOpen (domain Ω W) := (hc.1.1.preimage continuous_fst.fst).inter
    (ha.2.1.1.1.1.preimage ((continuous_fst.fst.fst.prodMk continuous_fst.snd.fst).prodMk
      continuous_fst.snd.snd))
  have hw : ContDiffOn ℝ ∞ (weight χ b ψ β) (domain Ω W) := by
    have hχ : ContDiff ℝ ∞ (fun z : Patch i k N => χ (readSlice z).1) :=
      χ.contDiff.comp (contDiff_fst.fst.fst.prodMk contDiff_fst.snd.fst)
    exact ((hχ.mul (hψ.1.comp contDiff_fst.snd.snd)).mul
      (hd.comp contDiff_fst.fst)).contDiffOn.mul (off_smooth ha.2.1 hb)
  have hi (s l : ℝ) : ContDiffOn ℝ ∞ (input a s l) (domain Ω W) := by
    apply (contDiffOn_const (c := (l ^ (-s) : ℝ))).smul
    apply ha.2.2.2.1.1.1.comp (f := fun z : Patch i k N => ((readSlice z).1,l • z.1.2.2))
    · unfold readSlice slicePoint; fun_prop
    · exact fun _ h => ⟨(ha.1 h.2).1,trivial⟩
  let μ := phaseOrder (Module.finrank ℝ (Base i k)) N m
  constructor
  · have e (n : ℕ) (R : ℝ) := factor (φ := φ) (Q := Q) (χ := χ) (a := a)
      (b := b) (ψ := ψ) (β := β) μ (L := 2^n) (by positivity) R
    simp_rw [e]
    apply sumHigh sc sep st hc ha.2.1 hD hsub ht haw
    · exact fun l hl => hsupp μ l (zero_lt_one.trans_le hl)
    · exact fun l _ => (hi μ l).mul hw
    · exact fun n => jets.mul (highInput ha.2.2.2.1.1 hD hsub ha.2.1 ha.1 n)
        (fixedJets hD ho hsub hw n) ho hsub (fun r => hi μ r.val.1) (fun _ => hw)
  · exact sumLow sc sep st hc ha.2.1 hD hsub ht haw
      (g := fun L => input a 0 L * weight χ b ψ β) (fun l hl _ => hsupp 0 l hl)
      (fun l _ _ => (hi 0 l).mul hw)
      (fun n => jets.mul (lowInput ha.2.2.2.1.1 hD hsub ho ha.1 n)
        (fixedJets hD ho hsub hw n) ho hsub (fun r => hi 0 r.val.1) (fun _ => hw))
      (s := N) (by exact_mod_cast hN)
open private existsCut zoomSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- Alter the phase off the active directions so that it tends to zero
at the zero section. No regularity of the supplied extension there is used. -/
private theorem continuousWave (ha : phaseRepresentation U Ω φ m a K) :
    ∃ ψ : Space i k N → ℝ, (∀ q, q.2 = 0 → ψ q = 0) ∧
      (∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q) ∧
      Continuous (fun q => Complex.exp (Complex.I * (ψ q : ℂ)) * a q * χ q.1) := by
  classical
  have hp := ha.2.1.1
  obtain ⟨L,hL,hs,hl⟩ := ha.2.2.1
  obtain ⟨C₀,hC₀⟩ := hL.exists_bound_of_continuousOn (hp.2.1.continuousOn.mono hs)
  let C := max C₀ 0
  have hC : ∀ q ∈ L, ‖φ q‖ ≤ C := fun q hq => (hC₀ q hq).trans (le_max_left _ _)
  let ψ := fun q => min (max (φ q) (-(‖q.2‖ * C))) (‖q.2‖ * C)
  have zero : ∀ q, q.2 = 0 → ψ q = 0 := by
    intro q hq
    simp [ψ,hq]
  have active : ∀ q ∈ tsupport a, q.2 ≠ 0 → q ∈ Ω ∧ ψ q = φ q := by
    intro q hq ht
    have he := hl q hq ht
    have hn := norm_pos_iff.mpr ht
    have hm := (hp.1.2 _ (hs he)).2 _ hn
    have eh := hp.2.2 _ (hs he) _ hn
    simp only [smul_inv_smul₀ hn.ne', Prod.mk.eta] at hm eh
    have hb : |φ q| ≤ ‖q.2‖ * C := by
      rw [eh, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_left (hC _ he) hn.le
    exact ⟨hm,by simp only [ψ, max_eq_left (abs_le.mp hb).1, min_eq_left (abs_le.mp hb).2]⟩
  refine ⟨ψ,zero,fun q hq ht => (active q hq ht).2,?_⟩
  rw [continuous_iff_continuousAt]
  intro q
  by_cases ht : q ∈ tsupport a
  · by_cases hc : q.1 ∈ tsupport χ
    · have hψ : ContinuousAt ψ q := by
        by_cases hz : q.2 = 0
        · rw [ContinuousAt,zero q hz]
          have hlim : Tendsto (fun z : Space i k N => ‖z.2‖ * C) (𝓝 q) (𝓝 0) := by
            simpa [hz] using (continuousAt_snd.norm.mul_const C).tendsto (x := q)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using hlim.neg) hlim ?_ (fun z => min_le_right _ _)
          intro z
          exact le_min (le_max_right _ _) (neg_le_self (mul_nonneg (norm_nonneg _)
            (le_max_right _ _)))
        · have hf := hp.2.1.continuousOn.continuousAt (hp.1.1.mem_nhds (active q ht hz).1)
          exact (hf.max (continuousAt_snd.norm.mul_const C).neg).min
            (continuousAt_snd.norm.mul_const C)
      have ham := ha.2.2.2.1.1.1.continuousOn.continuousAt
        ((U.isOpen.prod isOpen_univ).mem_nhds
          (show q ∈ (U : Set _) ×ˢ Set.univ from ⟨χ.tsupport_subset hc,trivial⟩))
      exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hψ)).cexp.mul ham).mul
        (χ.continuous.continuousAt.comp continuousAt_fst)
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hc)] with z hz
      simp [show χ z.1 = 0 from hz]
  · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
    simp [show a z = 0 from hz]
open private delta delta_annular existsCut zoomSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

private def localWave (ψ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (η : E k) (q : Space i k N) :=
  Complex.exp (Complex.I * (ψ q : ℂ)) * a q * χ q.1 *
    Complex.exp (-Complex.I * (inner ℝ q.1.2 η : ℂ))

private lemma integralForm (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) (η : E k) :
    ∃ ψ : Space i k N → ℝ,
      (∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q) ∧
      Continuous (localWave ψ a χ η) ∧
      ∀ (x : E i) (ε : ℝ), ε ≠ 0 →
        let G := fun u : E k × E N => localWave ψ a χ η (slicePoint x u) * ρ (ε • u.2)
        Integrable G (volume.prod volume) ∧
        partialCut φ a χ ρ η ε x = phaseFactor (i+k) N * ∫ u, G u ∂(volume.prod volume) := by
  obtain ⟨ψ,hz,heq,hc⟩ := continuousWave (χ := χ) ha
  refine ⟨ψ,heq,hc.mul (by fun_prop),?_⟩
  intro x ε he G
  have hg : Integrable G (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hp : Continuous (slicePoint (k := k) (N := N) x) := by unfold slicePoint; fun_prop
      exact ((hc.comp hp).mul (by unfold slicePoint; fun_prop)).mul
        (hρ.1.continuous.comp (by fun_prop))
    · apply HasCompactSupport.of_support_subset_isCompact
        ((χ.hasCompactSupport.image continuous_snd).prod (zoomSupport hρ.2.1 he))
      intro u hu
      change localWave ψ a χ η (slicePoint x u) * ρ (ε • u.2) ≠ 0 at hu
      refine ⟨⟨(x,u.1),subset_tsupport _ ?_,rfl⟩,subset_tsupport _ (right_ne_zero_of_mul hu)⟩
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
  refine ⟨hg,?_⟩
  rw [integral_prod G hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have dim : Module.finrank ℝ (Base i k) = i+k := by rw [Module.finrank_prod]; simp [E]
  simp only [cutoffWave,phaseCutoffKernel,euclideanVolume,dim,← integral_const_mul,
    ← integral_mul_const]
  apply integral_congr_ae
  have hn : ∀ᵐ t : E N, N = 0 ∨ t ≠ 0 := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun t => Or.inl h
    · have : NeZero N := ⟨h⟩
      simp [ae_iff,h]
  filter_upwards [hn] with t ht
  by_cases hb : a ((x,y),t) = 0
  · simp [G,localWave,slicePoint,hb]
  have e : ψ ((x,y),t) = (if N = 0 then fun _ => 0 else φ) ((x,y),t) := by
    split_ifs with h
    · subst N
      exact hz _ (Subsingleton.elim t 0)
    · exact heq _ (subset_tsupport _ hb) (ht.resolve_left h)
  simp only [G,localWave,slicePoint,e]
  ring

section
variable {f : E k × E N → ℂ} {Y : Set (E k)}
local notation "ν" => Measure.prod (volume : Measure (E k)) (volume : Measure (E N))

def stage (f : E k × E N → ℂ) (ρ : E N → ℂ) (L : ℝ) :=
  ∫ u, f u * ρ (L⁻¹ • u.2) ∂ν

lemma stageInt (hf : Continuous f) (hy : IsCompact Y)
    (hs : ∀ u, f u ≠ 0 → u.1 ∈ Y)
    (hr : Continuous ρ) (hk : HasCompactSupport ρ) {L : ℝ} (hl : 0 < L) :
    Integrable (fun u => f u * ρ (L⁻¹ • u.2)) ν := by
  apply Continuous.integrable_of_hasCompactSupport (hf.mul (hr.comp (by fun_prop)))
  apply HasCompactSupport.of_support_subset_isCompact
    (hy.prod (zoomSupport hk (inv_ne_zero hl.ne')))
  exact fun u hu => ⟨hs u (left_ne_zero_of_mul hu),subset_tsupport _ (right_ne_zero_of_mul hu)⟩

lemma zoom (hf : Continuous f) (hy : IsCompact Y)
    (hs : ∀ u, f u ≠ 0 → u.1 ∈ Y)
    (hr : Continuous ρ) (hk : HasCompactSupport ρ) {L : ℝ} (hl : 0 < L) :
    stage f ρ L = (L ^ N : ℝ) • ∫ u, f (u.1,L • u.2) * ρ u.2 ∂ν := by
  have hi : Integrable (fun u => f (u.1,L • u.2) * ρ u.2) ν := by
    apply Continuous.integrable_of_hasCompactSupport
      ((hf.comp (by fun_prop)).mul (hr.comp continuous_snd))
    apply HasCompactSupport.of_support_subset_isCompact (hy.prod hk)
    exact fun u hu => ⟨hs (u.1,L • u.2) (left_ne_zero_of_mul hu),
      subset_tsupport _ (right_ne_zero_of_mul hu)⟩
  unfold stage
  rw [integral_prod _ (stageInt hf hy hs hr hk hl),integral_prod _ hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simpa [smul_inv_smul₀ hl.ne',E] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
      (fun t => f (y,L • t) * ρ t) hl.le

lemma smallLimit (hf : Continuous f) (hy : IsCompact Y)
    (hs : ∀ u, f u ≠ 0 → u.1 ∈ Y) (hr : FrequencyCutoff ρ) (hN : N ≠ 0) :
    Tendsto (fun n => stage f ρ (dyadic n)) atTop (𝓝 0) := by
  let G := fun (L : ℝ) (u : E k × E N) => f (u.1,L • u.2) * ρ u.2
  have hc : Continuous G.uncurry := (hf.comp (continuous_snd.fst.prodMk
    (continuous_fst.smul continuous_snd.snd))).mul (hr.1.continuous.comp continuous_snd.snd)
  have ht : Continuous (fun L => ∫ u, G L u ∂ν) := by
    refine (continuous_parametric_integral_of_continuous (μ := ν) hc (hy.prod hr.2.1)).congr ?_
    intro L
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_contra hh
    exact hu ⟨hs (u.1,L • u.2) (left_ne_zero_of_mul hh),subset_tsupport _ (right_ne_zero_of_mul hh)⟩
  have hd : Tendsto dyadic atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have lim := (hd.pow N).smul (ht.continuousAt.tendsto.comp hd)
  rw [zero_pow hN,zero_smul] at lim
  exact lim.congr' (Eventually.of_forall fun n =>
    (zoom hf hy hs hr.1.continuous hr.2.1 (L := dyadic n) (by unfold dyadic; positivity)).symm)

lemma stageDiff (hf : Continuous f) (hy : IsCompact Y)
    (hs : ∀ u, f u ≠ 0 → u.1 ∈ Y) (hr : FrequencyCutoff ρ) {L : ℝ} (hl : 0 < L) :
    stage f ρ (L*2) - stage f ρ L = stage f (delta ρ) L := by
  unfold stage
  rw [← integral_sub (stageInt hf hy hs hr.1.continuous hr.2.1 (by positivity))
    (stageInt hf hy hs hr.1.continuous hr.2.1 hl)]
  simp only [delta,← mul_sub,mul_inv_rev,mul_smul]

end

def normFactor (i k N : ℕ) :=
  phaseFactor (i+k) N / (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k)

private def baseWave (ψ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (Q : Base i k → Space i k N) (R : ℝ)
    (p : Base i k) (u : E k × E N) :=
  localWave ψ a χ (R • p.2) (slicePoint p.1 u) *
    Complex.exp (-(Complex.I * ↑R * ↑(generating Q p)))

private def scaledBeta (β : Base i k × (E k × E N) → ℂ) (R : ℝ)
    (p : Base i k) (u : E k × E N) := β (p,u.1,R⁻¹ • u.2)

private lemma phaseEq (ha : phaseRepresentation U Ω φ m a K)
    {ψ : Space i k N → ℝ} (he : ∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q)
    (p : Base i k) (u : E k × E N) (hu : u.2 ≠ 0) {L : ℝ} (hl : 0 < L)
    (R : ℝ) :
    baseWave ψ a χ Q R p (u.1,L • u.2) =
      Complex.exp (Complex.I * ↑L * ↑(φ (slicePoint p.1 u)) -
        Complex.I * ↑R * (↑(inner ℝ u.1 p.2) + ↑(generating Q p))) *
        a ((p.1,u.1),L • u.2) * χ (p.1,u.1) := by
  by_cases hb : a ((p.1,u.1),L • u.2) = 0
  · simp [baseWave,localWave,slicePoint,hb]
  have hmem : ((p.1,u.1),L • u.2) ∈ tsupport a := subset_tsupport _ hb
  have hn := smul_ne_zero hl.ne' hu
  obtain ⟨D,_,hs,hm⟩ := ha.2.2.1
  have hq := hs (hm _ hmem hn)
  have hv := (ha.2.1.1.1.2 _ hq).2 _ (norm_pos_iff.mpr hn)
  simp only [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at hv
  have hw := (ha.2.1.1.1.2 _ hv).2 _ (inv_pos.mpr hl)
  simp only [inv_smul_smul₀ hl.ne'] at hw
  have hh := ha.2.1.1.2.2 _ hw _ hl
  simp only [baseWave,localWave,slicePoint,he _ hmem hn,hh,Complex.ofReal_mul,
    real_inner_smul_right]
  rw [show Complex.I * ↑L * ↑(φ ((p.1,u.1),u.2)) -
      Complex.I * ↑R * (↑(inner ℝ u.1 p.2) + ↑(generating Q p)) =
      Complex.I * (↑L * ↑(φ ((p.1,u.1),u.2))) +
        -Complex.I * (↑R * ↑(inner ℝ u.1 p.2)) + -(Complex.I * ↑R * ↑(generating Q p))
      by ring,Complex.exp_add,Complex.exp_add]
  ring

private lemma pieceEq (ha : phaseRepresentation U Ω φ m a K)
    {ψ : Space i k N → ℝ} (he : ∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q)
    {b : Base i k → ℂ} {p : Base i k} (hp : b p = 1)
    {β : Base i k × (E k × E N) → ℂ} {L R : ℝ} (hl : 0 < L) (hr : 0 < R)
    (u : E k × E N) :
    wave (phase φ Q) (input a 0 L * weight χ b (delta ρ) β) (L/(L+R)) (L+R) (p,u) =
    baseWave ψ a χ Q R p (u.1,L • u.2) *
      (1 - scaledBeta β R p (u.1,L • u.2)) * delta ρ u.2 := by
  by_cases hu : u.2 = 0
  · simp [wave,weight,delta,hu]
  have e : (L/(L+R))/(1-L/(L+R)) = R⁻¹ * L := by
    rw [show 1-L/(L+R) = R/(L+R) by field_simp; ring]
    field_simp
  rw [phaseEq ha he p u hu hl]
  have h : Complex.I * ↑(L+R) * ↑(phase φ Q ((p,u),L/(L+R))) =
      Complex.I * ↑L * ↑(φ (slicePoint p.1 u)) -
        Complex.I * ↑R * (↑(inner ℝ u.1 p.2) + ↑(generating Q p)) := by
    have hd : (L:ℂ) + ↑R ≠ 0 := by exact_mod_cast (show L+R ≠ 0 by positivity)
    simp only [phase,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_one]
    field_simp
    ring
  simp only [wave,Pi.mul_apply,input,weight,neg_zero,Real.rpow_zero,one_smul,h,hp,
    readSlice,slicePoint,off,rescale,e,mul_smul,scaledBeta]
  ring

private lemma nearStage (ha : phaseRepresentation U Ω φ m a K)
    {ψ : Space i k N → ℝ} (he : ∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q)
    {p : Base i k} {R : ℝ} (hr : 0 < R)
    {β : Base i k × (E k × E N) → ℂ} (hb : Admissible Ω W β)
    (hf : Continuous (baseWave ψ a χ Q R p)) (hρ : FrequencyCutoff ρ) :
    ∀ᶠ n : ℕ in atTop,
      normFactor i k N * stage (baseWave ψ a χ Q R p * scaledBeta β R p) ρ (2^n) =
        near φ a χ Q β R p := by
  let f := baseWave ψ a χ Q R p
  let G : E k × E N → ℂ := fun u => f (u.1,R • u.2) * β (p,u)
  have hG : Integrable G (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
      ((hf.comp (by fun_prop)).mul (hb.1.continuous.comp (by fun_prop)))
    apply HasCompactSupport.of_support_subset_isCompact (hb.2.1.image continuous_snd)
    exact fun u hu => ⟨(p,u),subset_tsupport _ (right_ne_zero_of_mul hu),rfl⟩
  obtain ⟨B,hB⟩ := hb.2.1.exists_bound_of_continuousOn
    (continuous_snd.snd.continuousOn : ContinuousOn
      (fun w : Base i k × (E k × E N) => w.2.2) (tsupport β))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hρ.2.2
  have hd : Tendsto dyadic atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have hl : Tendsto (fun n => dyadic n * R * B) atTop (𝓝 0) := by
    simpa using (hd.mul_const R).mul_const B
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  let F := fun u => f u * scaledBeta β R p u * ρ (dyadic n • u.2)
  have hi : Integrable F (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold F scaledBeta
      exact (hf.mul (hb.1.continuous.comp (by fun_prop))).mul
        (hρ.1.continuous.comp (by fun_prop))
    apply HasCompactSupport.of_support_subset_isCompact
      ((hb.2.1.image continuous_snd.fst).prod
        (zoomSupport hρ.2.1 (show dyadic n ≠ 0 by unfold dyadic; positivity)))
    intro u hu
    exact ⟨⟨(p,u.1,R⁻¹ • u.2),subset_tsupport _
      (right_ne_zero_of_mul (left_ne_zero_of_mul hu)),rfl⟩,
      subset_tsupport _ (right_ne_zero_of_mul hu)⟩
  have eq (u : E k × E N) : F (u.1,R • u.2) = G u := by
    simp only [F,scaledBeta,inv_smul_smul₀ hr.ne',G]
    by_cases hu : β (p,u) = 0
    · simp [hu]
    have hw : ρ (dyadic n • R • u.2) = 1 := by
      apply h
      rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_smul,
        Real.norm_of_nonneg (show 0 ≤ dyadic n by unfold dyadic; positivity),
        Real.norm_of_nonneg hr.le,← mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (hB (p,u) (subset_tsupport _ hu)) (by unfold dyadic; positivity)) hn
    rw [hw,mul_one]
  have subst : (∫ u, F u ∂volume.prod volume) =
      (R^N : ℝ) • ∫ u, G u ∂volume.prod volume := by
    rw [integral_prod _ hi,integral_prod _ hG,← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    have cv : (∫ t, F (y,t)) = (R^N : ℝ) • ∫ t, F (y,R • t) := by
      simpa [smul_inv_smul₀ hr.ne',E] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
          (fun t => F (y,R • t)) hr.le
    rw [cv]
    simp_rw [show ∀ t, F (y,R • t) = G (y,t) from fun t => eq (y,t)]
  change normFactor i k N * (∫ u, F u ∂volume.prod volume) = _
  rw [subst,Complex.real_smul,← mul_assoc]
  unfold near normFactor
  congr 1
  · push_cast
    ring
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : β (p,u) = 0
  · simp [G,hu]
  have hw : u.2 ≠ 0 := (ha.2.1.1.1.2 _ (hb.2.2 (subset_tsupport _ hu)).2).1
  unfold G f
  rw [phaseEq ha he p u hw hr]
  simp only [slicePhase,slicePoint,Complex.ofReal_sub]
  ring_nf

lemma telescope (f : ℝ → ℂ) (g : ℝ → ℂ) {c v : ℂ}
    (hi : Summable (fun n : ℕ => g (2^n)))
    (lo : Summable (fun n : ℕ => g (smallScale n)))
    (step : ∀ L : ℝ, 0 < L → f (L*2) - f L = g L)
    (ht : Tendsto (fun n : ℕ => c * f (2^n)) atTop (𝓝 v))
    (hz : Tendsto (fun n => f (dyadic n)) atTop (𝓝 0)) :
    v = c * ((∑' n : ℕ, g (2^n)) + ∑' n : ℕ, g (smallScale n)) := by
  apply tendsto_nhds_unique (l := atTop) (f := fun n : ℕ => c * f (2^n) - c * f (dyadic n))
  · simpa using ht.sub (hz.const_mul c)
  · apply ((hi.hasSum.tendsto_sum_nat.add lo.hasSum.tendsto_sum_nat).const_mul c).congr
    intro n
    change c * ((∑ j ∈ Finset.range n, g (2^j)) +
      ∑ j ∈ Finset.range n, g (smallScale j)) = _
    have h (j : ℕ) : g (2^j) = f (2^(j+1)) - f (2^j) := by
      rw [pow_succ,step _ (by positivity)]
    have l (j : ℕ) : g (smallScale j) = f (dyadic j) - f (dyadic (j+1)) := by
      rw [← step _ (by unfold smallScale; positivity)]
      have e : smallScale j = dyadic (j+1) := by simp [smallScale,dyadic,inv_pow]
      rw [e,show dyadic (j+1) * 2 = dyadic j by unfold dyadic; rw [pow_succ]; field_simp]
    simp_rw [h,l]
    rw [Finset.sum_range_sub (fun j => f (2^j)),Finset.sum_range_sub' (fun j => f (dyadic j))]
    simp only [dyadic,pow_zero,inv_one]
    ring

lemma identify (sc : SliceExpected.scale) (lim : SliceExpected.normalizedLimit)
    (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    (hρ : FrequencyCutoff ρ) (hN : N ≠ 0)
    {β : Base i k × (E k × E N) → ℂ} (hb : Admissible Ω W β)
    {b : Base i k → ℂ} {p : Base i k} (hp : p ∈ W) (he : b p = 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hi : Summable (fun n : ℕ => piece φ a Q χ b (delta ρ) β (2^n) R p))
    (lo : Summable (fun n : ℕ => piece φ a Q χ b (delta ρ) β (smallScale n) R p)) :
    amplitude φ a χ ρ (generating Q) (dilate p R) - near φ a χ Q β R p =
      normFactor i k N * ((∑' n : ℕ, piece φ a Q χ b (delta ρ) β (2^n) R p) +
        ∑' n : ℕ, piece φ a Q χ b (delta ρ) β (smallScale n) R p) := by
  have hr := zero_lt_one.trans_le hR
  obtain ⟨ψ,hψ,hw,hg⟩ := integralForm (χ := χ) ha hρ (R • p.2)
  let F := baseWave ψ a χ Q R p
  let B := scaledBeta β R p
  let f := fun u => F u * (1 - B u)
  have hf : Continuous F := (hw.comp (show
    Continuous (slicePoint (N := N) (k := k) p.1) by unfold slicePoint; fun_prop)).mul continuous_const
  have hB : Continuous B := hb.1.continuous.comp (by fun_prop)
  have hd : Continuous f := hf.mul (continuous_const.sub hB)
  have hy := χ.hasCompactSupport.image continuous_snd
  have hs (u) (h : F u ≠ 0) : u.1 ∈ Prod.snd '' tsupport χ := by
    refine ⟨(p.1,u.1),subset_tsupport _ ?_,rfl⟩
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hs' (u) (h : f u ≠ 0) := hs u (left_ne_zero_of_mul h)
  refine telescope (fun L => stage f ρ L) (fun L => piece φ a Q χ b (delta ρ) β L R p)
    hi lo ?_ ?_ (smallLimit hd hy hs' hρ hN)
  · intro L hl
    rw [stageDiff hd hy hs' hρ hl,
      zoom hd hy hs' (delta_annular hρ).1.continuous (delta_annular hρ).2.1 hl]
    unfold piece shellTerm osc
    rw [Pi.smul_apply,Real.rpow_natCast]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun u => (pieceEq (χ := χ) (Q := Q) (ρ := ρ) (β := β)
      ha hψ he hl hr u).symm
  · have h0 := lim hc ha hρ (dilate p R) ((hc.1.2 p hp).2 R hr)
    apply (h0.sub (tendsto_const_nhds (x := near φ a χ Q β R p))).congr'
    filter_upwards [nearStage ha hψ hr hb hf hρ] with n hn
    have hn0 : 0 < (2:ℝ)^n := by positivity
    have e : stage f ρ (2^n) = stage F ρ (2^n) - stage (F * B) ρ (2^n) := by
      unfold stage
      rw [← integral_sub (stageInt hf hy hs hρ.1.continuous hρ.2.1 hn0)
        (stageInt (hf.mul hB) hy (fun u h => hs u (left_ne_zero_of_mul h))
          hρ.1.continuous hρ.2.1 hn0)]
      apply integral_congr_ae
      filter_upwards with u
      simp only [f,Pi.mul_apply]
      ring
    rw [e,mul_sub,← hn]
    congr 1
    rw [(sc hc ha.2.1 hp hr).2]
    change partialCut φ a χ ρ (R • p.2) (dyadic n) p.1 / _ = _
    rw [(hg p.1 (dyadic n) (by unfold dyadic; positivity)).2]
    unfold normFactor stage F baseWave
    simp only [Complex.ofReal_mul,← mul_assoc,Complex.exp_neg,dyadic]
    rw [show (fun u : E k × E N => localWave ψ a χ (R • p.2) (slicePoint p.1 u) *
          (Complex.exp (Complex.I * ↑R * ↑(generating Q p)))⁻¹ * ρ (((2:ℝ)^n)⁻¹ • u.2)) =
        fun u => localWave ψ a χ (R • p.2) (slicePoint p.1 u) * ρ (((2:ℝ)^n)⁻¹ • u.2) *
          (Complex.exp (Complex.I * ↑R * ↑(generating Q p)))⁻¹ by funext u; ring,
      integral_mul_const]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

lemma combine {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : ℝ → X → ℂ} (hf : Rapid F) (hg : Rapid G) (c : ℂ) :
    Rapid (fun R => c • (F R + G R)) := by
  refine ⟨fun r hr => ((hf.1 r hr).add (hg.1 r hr)).const_smul c,fun t j => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.2 t j
  obtain ⟨B,hB,k⟩ := hg.2 t j
  refine ⟨‖c‖ * (C+B),by positivity,fun r hr p hp => ?_⟩
  have hd : ContDiff ℝ ∞ (F r + G r) := (hf.1 r hr).add (hg.1 r hr)
  unfold jetNorm
  rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)),norm_smul,
    iteratedFDeriv_add_apply ((hf.1 r hr).contDiffAt.of_le (by simp))
      ((hg.1 r hr).contDiffAt.of_le (by simp)),mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (h r hr p hp) (k r hr p hp))) (norm_nonneg _)

end JointExpansions.AN19.Principal.Tails

namespace JointExpansions.AN19.Principal
open Tails
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

theorem tails_conditional (sc : SliceExpected.scale) (sep : SliceExpected.separation)
    (st : SliceExpected.stationary) (ns : SliceExpected.nearSmooth)
    (lim : SliceExpected.normalizedLimit) : TailsExpected.tails := by
  intro i k N U K χ W Ω φ a m Q hc ha ρ hρ
  apply assemble ns hc ha
  intro p hp β hb he
  have hn : N ≠ 0 := by
    intro e
    subst N
    exact (ha.2.1.1.1.2 _ (hc.2.2.1 p hp).1.1).1 (Subsingleton.elim _ _)
  obtain ⟨b,hd,hk,hs,hp',h⟩ := localize hc hp he
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (inter_mem (hc.1.1.mem_nhds hp) hp')
  obtain ⟨⟨hi,hf⟩,⟨lo,hg⟩⟩ := both sc sep st hc ha (Nat.one_le_iff_ne_zero.mpr hn)
    hd hk hs (delta_annular hρ) hb h
  obtain ⟨hsmooth,hbounds⟩ := combine hf hg (normFactor i k N)
  refine ⟨V,ho,hm,fun _ hq => (hv hq).1,_,hsmooth,?_,?_⟩
  · intro t j
    obtain ⟨C,hC,h'⟩ := hbounds t j
    exact ⟨C,hC,fun R hr q _ => h' R hr q trivial⟩
  · intro R hr q hq
    exact identify sc lim hc ha hρ hn hb (hv hq).1 (show b q = 1 from (hv hq).2)
      hr (hi R hr q) (lo R hr q)

end JointExpansions.AN19.Principal

theorem _root_.«JointExpansions».«AN19».«Principal».«tails» : _root_.«JointExpansions».«AN19».«Principal».«TailsExpected».«tails» :=
  @_root_.«JointExpansions».«AN19».«Principal».«tails_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«Chart».«scale») (@_root_.«JointExpansions».«AN19».«Principal».«Chart».«separation») (@_root_.«JointExpansions».«AN19».«Principal».«Chart».«stationary») (@_root_.«JointExpansions».«AN19».«Principal».«nearSmooth») (@_root_.«JointExpansions».«AN19».«Principal».«normalizedLimit»)
