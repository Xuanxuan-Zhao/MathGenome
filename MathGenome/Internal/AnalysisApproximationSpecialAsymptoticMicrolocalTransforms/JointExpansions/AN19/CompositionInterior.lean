import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingDecay
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory Module
open scoped ContDiff
namespace JointExpansions.AN19.Composition.Dyadic.Interior
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
def decayPatch : MatchingDecay.Patch x w y n k where
  U := (U : Set _) ×ˢ (V : Set _)
  V := (V : Set _) ×ˢ (W : Set _)
  Ω := P.Ω
  Λ := Q.Ω
  φ := P.φ
  ψ := Q.φ
  uOpen := U.isOpen.prod V.isOpen
  vOpen := V.isOpen.prod W.isOpen
  sub₁ := P.rep.1
  sub₂ := Q.rep.1
  phase₁ := P.rep.2.1
  phase₂ := Q.rep.2.1
section Essential
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    {a : Z × E N → ℂ}

lemma essentialScale {Ω : Set (Z × E N)} (h : PhaseCone Ω)
    {q} (hq : q ∈ Ω ∩ phaseEssentialSupport a) {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ Ω ∩ phaseEssentialSupport a := by
  refine ⟨(h.2 _ hq.1).2 r hr,smul_ne_zero hr.ne' hq.2.1,?_⟩
  rintro ⟨V,hV,hp,hb⟩
  apply hq.2.2
  exact ⟨V,hV,by simpa [inv_smul_smul₀ hr.ne'] using
    (hV.2 _ hp).2 r⁻¹ (inv_pos.mpr hr),hb⟩

end Essential
open private scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
namespace Balance
abbrev Space (x y w n k : ℕ) := ℝ × Leg x y n × Leg y w k

def test (p : Space x y w n k) (z : Block n k y) :=
  p.1 * fderiv ℝ P.φ p.2.1 ((0,z.2.2),z.1) +
  (1-p.1) * fderiv ℝ Q.φ p.2.2 ((z.2.2,0),z.2.1)

def Matched (p : Space x y w n k) : Prop :=
  p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a ∧
  p.2.2 ∈ Q.Ω ∩ phaseEssentialSupport Q.a ∧
  p.2.1.1.2 = p.2.2.1.1 ∧ ∀ z, test P Q p z = 0

lemma interior {p} (hp : Matched P Q p) : 0 < p.1 ∧ 0 < 1-p.1 := by
  obtain ⟨ht,hu,hv,_,he⟩ := hp
  constructor
  · apply lt_of_le_of_ne ht.1
    intro hz
    have hne := (lt_min_iff.mp (FioLimits.slopePositive Q hv)).1
    apply (norm_pos_iff.mp hne)
    apply ContinuousLinearMap.ext
    intro v
    simpa only [test,← hz,sub_zero,zero_mul,one_mul,zero_add] using! he (0,v.2,v.1)
  · apply lt_of_le_of_ne (sub_nonneg.mpr ht.2)
    intro hz
    have hne := (lt_min_iff.mp (FioLimits.slopePositive P hu)).2
    apply (norm_pos_iff.mp hne)
    apply ContinuousLinearMap.ext
    intro v
    simpa only [test,← sub_eq_zero.mp hz.symm,sub_self,one_mul,zero_mul,add_zero] using!
      he (v.2,0,v.1)

open private radpos decode_scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
variable (L : Coordinates n k y) (b : E y)

def block (p : Space x y w n k) : Block n k y :=
  (p.1 • p.2.1.2,(1-p.1) • p.2.2.2,p.2.1.1.2)

def pack (p : Space x y w n k) : Point x w n k y :=
  ((p.2.1.1.1,p.2.2.1.2),L.symm (encode b (block p)))

lemma continuousPack : Continuous (pack (x := x) (w := w) L b) := by
  unfold pack encode block radius
  fun_prop

lemma packedLegs {p : Space x y w n k} (hu : p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a)
    (ht : 0 < p.1) (he : p.2.1.1.2 = p.2.2.1.1) :
    left L b (pack L b p) = (p.2.1.1,p.1 • p.2.1.2) ∧
    right L b (pack L b p) = (p.2.2.1,(1-p.1) • p.2.2.2) := by
  have hr : 0 < radius (block p) := radpos (smul_ne_zero ht.ne' hu.2.1)
  simp only [left,right,pack,L.apply_symm_apply,(Matching.change b _ hr).1]
  exact ⟨rfl,by change ((p.2.1.1.2,p.2.2.1.2),_) = _; rw [he]; rfl⟩

lemma testEq {p : Space x y w n k} (hu : p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a)
    (hv : p.2.2 ∈ Q.Ω ∩ phaseEssentialSupport Q.a)
    (ht : 0 < p.1) (hs : 0 < 1-p.1) (he : p.2.1.1.2 = p.2.2.1.1) (z : Block n k y) :
    test P Q p z = equations L b P.φ Q.φ (pack L b p)
      (p.1 • z.1,(1-p.1) • z.2.1,z.2.2) := by
  obtain ⟨h₁,h₂⟩ := packedLegs P L b hu ht he
  rw [equations,h₁,h₂,test,← scaleDiff P.rep.2.1.1 hu.1 ht,← scaleDiff Q.rep.2.1.1 hv.1 hs]

lemma relevantPack {p} (hp : Matched P Q p) : Relevant P Q L b (pack L b p) := by
  obtain ⟨ht,hs⟩ := interior P Q hp
  obtain ⟨_,hu,hv,he,hz⟩ := hp
  obtain ⟨h₁,h₂⟩ := packedLegs P L b hu ht he
  refine ⟨h₁.symm ▸ essentialScale P.rep.2.1.1.1 hu ht,
    h₂.symm ▸ essentialScale Q.rep.2.1.1.1 hv hs,?_⟩
  intro z
  have eq := (testEq P Q L b hu hv ht hs he (p.1⁻¹ • z.1,(1-p.1)⁻¹ • z.2.1,z.2.2)).symm.trans
    (hz _)
  simpa only [smul_inv_smul₀ ht.ne',smul_inv_smul₀ hs.ne'] using eq
end Balance

variable (L : Coordinates n k y) (b : E y)
abbrev Param (x w y n k : ℕ) := MatchingDecay.Point x w y n k
def legs (p : MatchingDecay.Point x w y n k) : Balance.Space x y w n k :=
  (p.1,MatchingDecay.left p,MatchingDecay.right p)
def chart (p : MatchingDecay.Point x w y n k) := Balance.pack L b (legs p)

lemma chartContinuous : Continuous (chart (x := x) (w := w) L b) := by
  apply (Balance.continuousPack L b).comp
  unfold legs MatchingDecay.left MatchingDecay.right
  fun_prop

def rapidLeft (p : Param x w y n k) :=
  0 < p.1 ∧ MatchingDecay.left p ∉ closure (phaseEssentialSupport P.a)

def rapidRight (p : Param x w y n k) :=
  0 < 1-p.1 ∧ MatchingDecay.right p ∉ closure (phaseEssentialSupport Q.a)

lemma ofClosure {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    {a : Z × E N → ℂ} {q : Z × E N} (hn : q.2 ≠ 0)
    (hq : q ∈ closure (phaseEssentialSupport a)) : q ∈ phaseEssentialSupport a := by
  refine ⟨hn,?_⟩
  rintro ⟨D,ho,hd,hb⟩
  obtain ⟨u,hu,he⟩ := mem_closure_iff.mp hq D ho.1 hd
  exact he.2 ⟨D,ho,hu,hb⟩

/-- At an endpoint only the active phase needs an essential support test. -/
theorem alternative {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ}
    (hm : ∀ q, Relevant P Q L b q → ∀ᶠ u in 𝓝 q, ∑ i, ψ i u = 1)
    {p : Param x w y n k} (ht : p.1 ∈ Set.Icc (0:ℝ) 1)
    (hv : MatchingDecay.valid (decayPatch P Q) p)
    (hc : p ∈ tsupport (fun u => 1 - ∑ i, ψ i (chart L b u))) :
    MatchingDecay.gradient (decayPatch P Q) p ≠ 0 ∨ rapidLeft P p ∨ rapidRight Q p := by
  by_contra! h
  have hl (ht : 0 < p.1) : MatchingDecay.left p ∈ P.Ω ∩ phaseEssentialSupport P.a :=
    ⟨hv.1,ofClosure (P.rep.2.1.1.1.2 _ hv.1).1 (Classical.byContradiction fun he => h.2.1 ⟨ht,he⟩)⟩
  have hr (ht : 0 < 1-p.1) : MatchingDecay.right p ∈ Q.Ω ∩ phaseEssentialSupport Q.a :=
    ⟨hv.2,ofClosure (Q.rep.2.1.1.1.2 _ hv.2).1 (Classical.byContradiction fun he => h.2.2 ⟨ht,he⟩)⟩
  have hz (z) : Balance.test P Q (legs p) z = 0 :=
    (MatchingDecay.gradient_apply hv (z.2.2,z.1,z.2.1)).symm.trans
      (DFunLike.congr_fun h.1 _)
  have a : 0 < p.1 := by
    apply lt_of_le_of_ne ht.1
    intro e
    apply norm_pos_iff.mp (lt_min_iff.mp (FioLimits.slopePositive Q (hr (by rw [← e]; simp)))).1
    apply ContinuousLinearMap.ext
    intro v
    simpa only [Balance.test,legs,← e,sub_zero,zero_mul,one_mul,zero_add] using! hz (0,v.2,v.1)
  have c : 0 < 1-p.1 := by
    apply lt_of_le_of_ne (sub_nonneg.mpr ht.2)
    intro e
    apply norm_pos_iff.mp (lt_min_iff.mp (FioLimits.slopePositive P (hl a))).2
    apply ContinuousLinearMap.ext
    intro v
    simpa only [Balance.test,legs,← sub_eq_zero.mp e.symm,sub_self,one_mul,zero_mul,add_zero]
      using! hz (v.2,0,v.1)
  have he := hm _ (Balance.relevantPack P Q L b (p := legs p) ⟨ht,hl a,hr c,rfl,hz⟩)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hc
  filter_upwards [(chartContinuous L b).continuousAt.eventually he] with u hu
  exact sub_eq_zero.mpr hu.symm

section Partition
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma separate {K A B : Set X} (hk : IsCompact K) (ha : IsOpen A) (hb : IsOpen B)
    (hc : K ⊆ A ∪ B) :
    ∃ g : X → ℂ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ A ∧
      K ∩ tsupport (fun u => 1 - g u) ⊆ B := by
  have h := hk.inter_right hb.isClosed_compl
  have hs : A ∈ 𝓝ˢ (K ∩ Bᶜ) :=
    mem_nhdsSet_iff_forall.mpr fun _ hp => ha.mem_nhds ((hc hp.1).resolve_right hp.2)
  obtain ⟨D,hd,hsd,hda⟩ := h.exists_isOpen_closure_subset hs
  obtain ⟨T,ht,hst,htd⟩ := h.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun _ hp => hd.mem_nhds (hsd hp))
  obtain ⟨f,hf,_,he,hf'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hd
    isClosed_closure htd
  refine ⟨Complex.ofRealCLM ∘ f,Complex.ofRealCLM.contDiff.comp hf,?_,?_⟩
  · apply Set.Subset.trans _ hda
    rw [← he]
    exact closure_mono fun z hz e => hz (by simp [show f z = 0 from e])
  · rintro p ⟨hp,hg⟩
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hg
    filter_upwards [ht.mem_nhds (hst ⟨hp,hn⟩)] with z hz
    simp [(hf' z).mp (subset_closure hz)]

lemma partition {K A B C : Set X} (hk : IsCompact K) (ha : IsOpen A) (hb : IsOpen B)
    (hc : IsOpen C) (h : K ⊆ A ∪ (B ∪ C)) :
    ∃ f g r : X → ℂ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      (∀ p, f p + g p + r p = 1) ∧ K ∩ tsupport f ⊆ A ∧
      K ∩ tsupport g ⊆ B ∧ K ∩ tsupport r ⊆ C := by
  obtain ⟨f,hf,hfa,hf'⟩ := separate hk ha (hb.union hc) h
  obtain ⟨g,hg,hgb,hg'⟩ := separate (hk.inter_right (isClosed_tsupport _)) hb hc hf'
  refine ⟨f,(fun p => (1 - f p) * g p),(fun p => (1 - f p) * (1 - g p)),hf,
    (contDiff_const.sub hf).mul hg,(contDiff_const.sub hf).mul (contDiff_const.sub hg),
    fun p => by ring,fun _ hp => hfa hp.2,?_,?_⟩
  · exact fun _ hp => hgb (closure_mono (fun _ he => right_ne_zero_of_mul he) hp.2)
  · exact fun _ hp => hg' ⟨⟨hp.1,closure_mono (fun _ he => left_ne_zero_of_mul he) hp.2⟩,
      closure_mono (fun _ he => right_ne_zero_of_mul he) hp.2⟩
end Partition

open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open Shells
lemma increment_scaled {d : ℕ} (α : E d → ℂ) (j : ℕ) (θ : E d) :
    increment (zoom α) (j+1) ((2:ℝ)^j • θ) = delta α θ := by
  have e : scale j * 2^j = 1 := by
    rw [scale,← mul_pow]; norm_num
  have e' : scale (j+1) * 2^j = (2:ℝ)⁻¹ := by
    rw [scale,pow_succ',mul_assoc,show (1/2:ℝ)^j * 2^j = 1 from e]; norm_num
  simp only [increment,Pi.sub_apply,zoom,smul_smul,e,e',one_smul,delta]

def carrier (A : Set (Leg x y n)) (B : Set (Leg y w k)) :=
  {p : Param x w y n k | p.1 ∈ Set.Icc (0:ℝ) 1 ∧ MatchingDecay.left p ∈ A ∧
    MatchingDecay.right p ∈ B}

lemma compactCarrier {A : Set (Leg x y n)} {B : Set (Leg y w k)}
    (ha : IsCompact A) (hb : IsCompact B) : IsCompact (carrier A B) := by
  let F : Balance.Space x y w n k → Param x w y n k := fun p =>
    (p.1,(p.2.1.1.1,p.2.2.1.2),p.2.1.1.2,p.2.1.2,p.2.2.2)
  have hf : Continuous F := by unfold F; fun_prop
  let D := Set.Icc (0:ℝ) 1 ×ˢ A ×ˢ B
  have hd : IsCompact D := isCompact_Icc.prod (ha.prod hb)
  have he : carrier A B = legs ⁻¹' D := rfl
  have hl : Continuous (legs (x := x) (w := w) (y := y) (n := n) (k := k)) := by
    unfold legs MatchingDecay.left MatchingDecay.right
    fun_prop
  rw [he]
  exact (hd.image hf).of_isClosed_subset (hd.isClosed.preimage hl)
    (fun p hp => ⟨legs p,hp,rfl⟩)

def weights (α : E n → ℂ) (β : E k → ℂ) (R T : ℝ) (p : Param x w y n k) :=
  FioLimits.shellWeight P (delta α) R (MatchingDecay.left p) *
  FioLimits.shellWeight Q (delta β) T (MatchingDecay.right p)

theorem commonCarrier {α : E n → ℂ} {β : E k → ℂ}
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) :
    ∃ K : Set (Param x w y n k), IsCompact K ∧
      (∀ p ∈ K, p.1 ∈ Set.Icc (0:ℝ) 1 ∧ MatchingDecay.valid (decayPatch P Q) p) ∧
      ∀ R T : ℝ, 0 < R → 0 < T → ∀ p, p.1 ∈ Set.Icc (0:ℝ) 1 →
        p ∈ tsupport (weights P Q α β R T) → p ∈ K := by
  obtain ⟨A,hs,hk,ha'⟩ := FioLimits.commonShell P (delta_annular ha)
  obtain ⟨B,ht,hl,hb'⟩ := FioLimits.commonShell Q (delta_annular hb)
  refine ⟨carrier A B,compactCarrier hk hl,fun _ h => ⟨h.1,hs h.2.1,ht h.2.2⟩,?_⟩
  intro R T hr ht' p hp h
  refine ⟨hp,ha' R hr ?_,hb' T ht' ?_⟩
  · exact closure_minimal (s := Function.support (weights P Q α β R T))
      (t := MatchingDecay.left ⁻¹' tsupport (FioLimits.shellWeight P (delta α) R))
      (fun _ he => subset_tsupport _ (left_ne_zero_of_mul he))
      ((isClosed_tsupport _).preimage (by unfold MatchingDecay.left; fun_prop)) h
  · exact closure_minimal (s := Function.support (weights P Q α β R T))
      (t := MatchingDecay.right ⁻¹' tsupport (FioLimits.shellWeight Q (delta β) T))
      (fun _ he => subset_tsupport _ (right_ne_zero_of_mul he))
      ((isClosed_tsupport _).preimage (by unfold MatchingDecay.right; fun_prop)) h

lemma chart_ne {p : Param x w y n k} (hv : MatchingDecay.valid (decayPatch P Q) p) :
    (chart L b p).2 ≠ 0 := by
  intro h
  have e := congrArg L h
  simp only [chart,Balance.pack,L.apply_symm_apply,map_zero] at e
  by_cases hp : p.1 = 0
  · have hq : (1-p.1) • (MatchingDecay.right p).2 = 0 :=
      congrArg (fun u => u.2.1) e
    exact (Q.rep.2.1.1.1.2 _ hv.2).1 (by simpa [hp] using hq)
  · exact smul_ne_zero hp (P.rep.2.1.1.1.2 _ hv.1).1 (congrArg Prod.fst e)

lemma window_scale {D : Set (Point x w n k y)} (hd : PhaseCone D)
    {ψ : Point x w n k y → ℂ} (hw : Window D ψ)
    (q : Point x w n k y) {r : ℝ} (hr : 0 < r) : ψ (q.1,r • q.2) = ψ q := by
  by_cases hn : q.2 = 0
  · rw [hn,smul_zero,← hn]
  by_cases h : q ∈ D
  · exact hw.2.2 q h r hr
  have hs (p : Point x w n k y) (hp : p ∈ tsupport ψ) (ht : p.2 ≠ 0) : p ∈ D := by
    obtain ⟨K,_,hk,hk'⟩ := hw.1
    have hu := (hd.2 _ (hk (hk' p hp ht))).2 ‖p.2‖ (norm_pos_iff.mpr ht)
    simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using hu
  rw [image_eq_zero_of_notMem_tsupport (f := ψ) (x := q) (fun hp => h (hs q hp hn))]
  apply image_eq_zero_of_notMem_tsupport
  intro hp
  have hh := (hd.2 _ (hs _ hp (smul_ne_zero hr.ne' hn))).2 r⁻¹ (inv_pos.mpr hr)
  exact h (by simpa [inv_smul_smul₀ hr.ne'] using hh)

open MatchingDecay (R S rate ratio r1 s1 rate1 ratio_mem Idx Fiber Base)

lemma chart_scaled (i : Idx) (z : Base x w) (u : Fiber y n k) :
    L.symm (encode b (R i • u.2.1,S i • u.2.2,u.1)) =
      rate i • (chart L b (ratio i,z,u)).2 := by
  have hr := zero_lt_one.trans_le (rate1 i)
  have h₁ : rate i * ratio i = R i := mul_div_cancel₀ _ hr.ne'
  have h₂ : rate i * (1-ratio i) = S i := by
    rw [mul_sub,mul_one,h₁,MatchingDecay.rate,add_sub_cancel_left]
  let t := Balance.block (legs (ratio i,z,u))
  have he : (R i • u.2.1,S i • u.2.2,u.1) =
      (rate i • t.1,rate i • t.2.1,t.2.2) := by
    simp only [t,Balance.block,legs,MatchingDecay.left,MatchingDecay.right,smul_smul,h₁,h₂]
  rw [he]
  change _ = rate i • L.symm (encode b t)
  rw [← map_smul]
  congr 1
  have h : radius (rate i • t.1,rate i • t.2.1,t.2.2) = rate i * radius t := by
    simp only [radius,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,← mul_add,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  simp only [encode,h,mul_smul,Prod.smul_mk]

def remainder {l : ℕ} (ψ : Fin l → Point x w n k y → ℂ) (p : Param x w y n k) :=
  1 - ∑ i, ψ i (chart L b p)

lemma eventually_normalized {D : Set (Point x w n k y)} (hd : PhaseCone D)
    {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ} (hw : ∀ a, Window D (ψ a))
    {χ : E (n+k+y) → ℂ} (hχ : SymbolCutoff χ)
    {K : Set (Param x w y n k)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, MatchingDecay.valid (decayPatch P Q) p) :
    ∃ M : ℕ, ∀ i : Idx, M ≤ i.1 ∨ M ≤ i.2 → ∀ z : Base x w, ∀ u : Fiber y n k,
      (ratio i,z,u) ∈ K →
      let q := L.symm (encode b (R i • u.2.1,S i • u.2.2,u.1))
      1 - χ q * ∑ a, ψ a (z,q) = remainder L b ψ (ratio i,z,u) := by
  obtain ⟨C,hC⟩ := Matching.largeCut hk (chartContinuous L b).snd
    (fun p hp => chart_ne P Q L b (hv p hp)) hχ
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine ⟨M,?_⟩
  intro i hi z u hu
  have h : C < rate i := by
    rcases hi with hi|hi
    · exact (hM.trans_le (pow_le_pow_right₀ (by norm_num) hi)).trans_le
        (le_add_of_nonneg_right (zero_le_one.trans (s1 i)))
    · exact (hM.trans_le (pow_le_pow_right₀ (by norm_num) hi)).trans_le
        (le_add_of_nonneg_left (zero_le_one.trans (r1 i)))
  dsimp only
  rw [chart_scaled,(hC _ (rate1 i) h _ hu).self_of_nhds,one_mul,remainder]
  congr 1
  exact Finset.sum_congr rfl fun a _ =>
    window_scale hd (hw a) (chart L b (ratio i,z,u)) (zero_lt_one.trans_le (rate1 i))

lemma chart_smooth {p : Param x w y n k} (hv : MatchingDecay.valid (decayPatch P Q) p) :
    ContDiffAt ℝ ∞ (chart L b) p := by
  let F : Param x w y n k → Block n k y := fun u => Balance.block (legs u)
  have hf : ContDiff ℝ ∞ F := by
    unfold F Balance.block legs MatchingDecay.left MatchingDecay.right
    fun_prop
  have h : 0 < ‖(F p).1‖^2 + ‖(F p).2.1‖^2 := by
    by_cases hp : p.1 = 0
    · have he : (F p).2.1 ≠ 0 := smul_ne_zero (by rw [hp]; simp : 1-p.1 ≠ 0)
        (Q.rep.2.1.1.1.2 _ hv.2).1
      positivity
    have he : (F p).1 ≠ 0 := smul_ne_zero hp (P.rep.2.1.1.1.2 _ hv.1).1
    positivity
  have hr : ContDiffAt ℝ ∞ (fun u => radius (F u)) p :=
    ((hf.fst.contDiffAt.norm_sq ℝ).add (hf.snd.fst.contDiffAt.norm_sq ℝ)).sqrt h.ne'
  exact contDiffAt_snd.fst.prodMk (L.symm.contDiff.contDiffAt.comp p
    (hf.fst.contDiffAt.prodMk (hf.snd.fst.contDiffAt.prodMk
      (hr.smul (hf.snd.snd.contDiffAt.sub contDiffAt_const)))))

lemma remainder_smooth {D : Set (Point x w n k y)}
    {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ} (hw : ∀ a, Window D (ψ a))
    {p : Param x w y n k} (hv : MatchingDecay.valid (decayPatch P Q) p) :
    ContDiffAt ℝ ∞ (remainder L b ψ) p := by
  apply contDiffAt_const.sub
  apply ContDiffAt.sum
  intro i _
  exact ((hw i).2.1.contDiffAt (continuous_snd.continuousAt.eventually_ne
    (chart_ne P Q L b hv))).comp p (chart_smooth P Q L b hv)

open private jets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open FioLimits (normalizedWeight weightSmooth weightJets pullJets mulJets rapidRays symbolRays rays)

def scaledWeights (α : E n → ℂ) (β : E k → ℂ) (s t : ℝ) (i : Idx)
    (p : Param x w y n k) :=
  normalizedWeight P (delta α) (fun _ => 1) s (R i) (MatchingDecay.left p) *
  normalizedWeight Q (delta β) (fun _ => 1) t (S i) (MatchingDecay.right p)

variable {α : E n → ℂ} {β : E k → ℂ}

lemma scaledSmooth (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (s t : ℝ) (i : Idx) :
    ContDiff ℝ ∞ (scaledWeights P Q α β s t i) :=
  ((weightSmooth P (delta_annular ha) (contDiff_const (c := (1 : ℂ))) s
    (zero_lt_one.trans_le (r1 i))).comp (MatchingDecay.proj₁ x w y n k).contDiff).mul
  ((weightSmooth Q (delta_annular hb) (contDiff_const (c := (1 : ℂ))) t
    (zero_lt_one.trans_le (s1 i))).comp (MatchingDecay.proj₂ x w y n k).contDiff)

def orderOf {x y n : ℕ} {A : Opens (E x)} {B : Opens (E y)} (T : FioLimits.Patch A B n) :=
  phaseOrder (finrank ℝ (E x × E y)) n T.order

lemma legBounds {K : Set (Leg x y n)} (hk : IsCompact K) (hs : K ⊆ P.Ω) {s : ℝ}
    (he : s = orderOf P ∨ ∀ p ∈ K, p ∉ phaseEssentialSupport P.a) :
    phaseBounds (rays K) s P.a := by
  rcases he with rfl|he
  · exact symbolRays P.rep.2.2.2.1.1 hk (fun _ hp => P.rep.1 (hs hp))
  exact rapidRays P.rep.2.2.2.1.1 hk
    (fun _ hp => ⟨(P.rep.1 (hs hp)).1,(P.rep.2.1.1.1.2 _ (hs hp)).1⟩) he s

lemma scaledJets (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    {K : Set (Param x w y n k)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, MatchingDecay.valid (decayPatch P Q) p) {s t : ℝ}
    (hs : s = orderOf P ∨ ∀ p ∈ K, MatchingDecay.left p ∉ phaseEssentialSupport P.a)
    (ht : t = orderOf Q ∨ ∀ p ∈ K, MatchingDecay.right p ∉ phaseEssentialSupport Q.a)
    (j : ℕ) : jets K j (scaledWeights P Q α β s t) := by
  let A := MatchingDecay.proj₁ x w y n k
  let B := MatchingDecay.proj₂ x w y n k
  have hA := hk.image A.continuous
  have hB := hk.image B.continuous
  have h₁ : A '' K ⊆ P.Ω := Set.image_subset_iff.mpr fun p hp => (hv p hp).1
  have h₂ : B '' K ⊆ Q.Ω := Set.image_subset_iff.mpr fun p hp => (hv p hp).2
  have r := legBounds P hA h₁ (hs.imp_right fun e _ ⟨p,hp,he⟩ => he ▸ e p hp)
  have u := legBounds Q hB h₂ (ht.imp_right fun e _ ⟨p,hp,he⟩ => he ▸ e p hp)
  have f := fun i => weightSmooth P (delta_annular ha) (contDiff_const (c := (1:ℂ))) s
    (zero_lt_one.trans_le (r1 i))
  have g := fun i => weightSmooth Q (delta_annular hb) (contDiff_const (c := (1:ℂ))) t
    (zero_lt_one.trans_le (s1 i))
  exact mulJets (fun i => (f i).comp A.contDiff) (fun i => (g i).comp B.contDiff)
    (pullJets f (weightJets P (delta_annular ha) contDiff_const hA h₁ r r1 j) A
      (Set.mapsTo_image _ _))
    (pullJets g (weightJets Q (delta_annular hb) contDiff_const hB h₂ u s1 j) B
      (Set.mapsTo_image _ _))

open FioLimits (integrate waveAmp waveSmooth waveCompact parametricDecay integrateSmooth sliceJet)
abbrev Total (x w y n k : ℕ) := (ℝ × Base x w) × Fiber y n k
def assoc (x w y n k : ℕ) : Total x w y n k ≃L[ℝ] Param x w y n k :=
  ContinuousLinearEquiv.prodAssoc ℝ _ _ _

def part (α : E n → ℂ) (β : E k → ℂ) (f : Param x w y n k → ℂ)
    (s t : ℝ) (i : Idx) (z : Base x w) :=
  ∫ u : Fiber y n k, let p := (ratio i,z,u)
    waveAmp (MatchingDecay.combined (decayPatch P Q)) (rate i)
      (fun v => f v * scaledWeights P Q α β s t i v) p

lemma extendCombined {K : Set (Param x w y n k)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, MatchingDecay.valid (decayPatch P Q) p) :
    ∃ φ : Param x w y n k → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ p ∈ K, φ =ᶠ[𝓝 p] MatchingDecay.combined (decayPatch P Q) := by
  let D := decayPatch P Q
  obtain ⟨F,hF,he⟩ := FioLimits.extendedPhase P (hk.image (MatchingDecay.proj₁ x w y n k).continuous)
    (Set.image_subset_iff.mpr fun p hp => (hv p hp).1)
  obtain ⟨G,hG,hg⟩ := FioLimits.extendedPhase Q (hk.image (MatchingDecay.proj₂ x w y n k).continuous)
    (Set.image_subset_iff.mpr fun p hp => (hv p hp).2)
  let A := MatchingDecay.proj₁ x w y n k
  let B := MatchingDecay.proj₂ x w y n k
  refine ⟨fun p => p.1 * F (A p) + (1-p.1) * G (B p),
    (contDiff_fst.mul (hF.comp A.contDiff)).add
      ((contDiff_const.sub contDiff_fst).mul (hG.comp B.contDiff)),?_⟩
  intro p hp
  filter_upwards [A.continuous.continuousAt.eventually (he _ ⟨p,hp,rfl⟩),
    B.continuous.continuousAt.eventually (hg _ ⟨p,hp,rfl⟩)] with u hu hu'
  rw [hu,hu']
  rfl

/-- Integration by parts with ratio as an additional base parameter.
The zero-gain case also applies to rapid pieces at stationary points. -/
theorem partEstimate (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    {f : Param x w y n k → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hv : ∀ p ∈ tsupport f, MatchingDecay.valid (decayPatch P Q) p) {s t : ℝ}
    (hs : s = orderOf P ∨ ∀ p ∈ tsupport f, MatchingDecay.left p ∉ phaseEssentialSupport P.a)
    (ht : t = orderOf Q ∨ ∀ p ∈ tsupport f, MatchingDecay.right p ∉ phaseEssentialSupport Q.a)
    {M : ℕ} (hl : M = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ tsupport f,
      c ≤ ‖MatchingDecay.gradient (decayPatch P Q) p‖) (j : ℕ) :
    (∀ i, ContDiff ℝ ∞ (part P Q α β f s t i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ j (part P Q α β f s t i) z‖ ≤
      C * rate i ^ j * (rate i ^ M)⁻¹ := by
  let : (volume : Measure (Fiber y n k)).IsAddHaarMeasure := MatchingDecay.fiberHaar
  let E := assoc x w y n k
  let K := E ⁻¹' tsupport f
  have hK : IsCompact K := E.toHomeomorph.isCompact_preimage.mpr hk.isCompact
  obtain ⟨φ,hφ,hφ'⟩ := extendCombined P Q hk.isCompact hv
  let g := fun i p => f p * scaledWeights P Q α β s t i p
  have hg (i) : ContDiff ℝ ∞ (g i) := hf.mul (scaledSmooth P Q ha hb s t i)
  have hd (i) : ContDiff ℝ ∞ (g i ∘ E) := (hg i).comp E.contDiff
  have hu (i) : tsupport (g i ∘ E) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    exact fun _ h => subset_tsupport _ (left_ne_zero_of_mul h)
  have hj : jets K (M+j) (fun i => g i ∘ E) :=
    pullJets hg (mulJets (fun _ => hf) (scaledSmooth P Q ha hb s t)
      (FioLimits.fixedJets hk.isCompact hf) (scaledJets P Q ha hb hk.isCompact hv hs ht _))
      E.toContinuousLinearMap (fun _ h => h)
  have hL : FioLimits.Lower K (φ ∘ E) M := by
    rcases hl with h|⟨c,hc,h⟩
    · exact Or.inl h
    refine Or.inr ⟨c,hc,?_⟩
    rintro ⟨⟨r,z⟩,u⟩ hp
    have he : (fun v => φ (r,z,v)) =ᶠ[𝓝 u]
        (fun v => MatchingDecay.combined (decayPatch P Q) (r,z,v)) :=
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
        (hφ' (r,z,u) hp)
    have d := ((hφ.comp E.contDiff).differentiable (by simp) ((r,z),u)).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (r,z) u)
    have eq : MatchingDecay.gradient (decayPatch P Q) (r,z,u) =
        (fderiv ℝ (φ ∘ E) ((r,z),u)).comp (ContinuousLinearMap.inr ℝ _ _) :=
      he.fderiv_eq.symm.trans d.fderiv
    rw [← eq]
    exact h _ hp
  let H := fun i => integrate volume (waveAmp (φ ∘ E) (rate i) (g i ∘ E))
  have hH (i) : ContDiff ℝ ∞ (H i) := integrateSmooth volume
    (waveSmooth (hφ.comp E.contDiff) _ (hd i)) (waveCompact hK (hu i) _ _)
  have eq (i) : part P Q α β f s t i = fun z => H i (ratio i,z) := by
    funext z
    apply integral_congr_ae
    filter_upwards with u
    let p := (ratio i,z,u)
    change waveAmp _ _ (g i) p = waveAmp φ (rate i) (g i) p
    by_cases hp : p ∈ tsupport f
    · simp only [waveAmp,(hφ' p hp).self_of_nhds]
    simp [waveAmp,g,image_eq_zero_of_notMem_tsupport hp]
  obtain ⟨C,hC,h⟩ := parametricDecay volume (hφ.comp E.contDiff) hK hL rate1 j hd hu hj
  refine ⟨fun i => ?_,C,hC,fun i z => ?_⟩
  · rw [eq]
    exact (hH i).comp (contDiff_const.prodMk contDiff_id)
  · rw [eq]
    exact (sliceJet (hH i) _ _ _).trans (h i _)

open MatchingDecay (factor factor_poly)
def piece (α : E n → ℂ) (β : E k → ℂ) (f : Param x w y n k → ℂ) (i : Idx) :=
  factor x w y n k 0 0 i • part P Q α β f 0 0 i

lemma piece_eq (α : E n → ℂ) (β : E k → ℂ) (f : Param x w y n k → ℂ)
    (i : Idx) (s t : ℝ) :
    piece P Q α β f i = factor x w y n k s t i • part P Q α β f s t i := by
  have hr := zero_lt_one.trans_le (r1 i)
  have ht := zero_lt_one.trans_le (s1 i)
  have hr' : ((R i ^ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hr s).ne'
  have ht' : ((S i ^ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos ht t).ne'
  funext z
  simp only [piece,part,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [waveAmp,scaledWeights,normalizedWeight,FioLimits.renorm,Pi.smul_apply,
    Complex.real_smul,neg_zero,Real.rpow_zero,Real.rpow_neg hr.le,Real.rpow_neg ht.le,
    Complex.ofReal_inv,Complex.ofReal_one,factor]
  field_simp

def Good (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
    (f : Param x w y n k → ℂ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
  ∀ p ∈ tsupport f, MatchingDecay.valid (decayPatch P Q) p

variable {f : Param x w y n k → ℂ}
lemma pieceBound (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (hf : Good P Q f) (j M : ℕ) {s t : ℝ}
    (hs : s = orderOf P ∨ ∀ p ∈ tsupport f, MatchingDecay.left p ∉ phaseEssentialSupport P.a)
    (ht : t = orderOf Q ∨ ∀ p ∈ tsupport f, MatchingDecay.right p ∉ phaseEssentialSupport Q.a)
    (hl : M = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ tsupport f,
      c ≤ ‖MatchingDecay.gradient (decayPatch P Q) p‖) :
    (∀ i, ContDiff ℝ ∞ (piece P Q α β f i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ j (piece P Q α β f i) z‖ ≤
      ‖factor x w y n k s t i‖ * (C * rate i ^ j * (rate i ^ M)⁻¹) := by
  obtain ⟨h,C,hC,h'⟩ := partEstimate P Q ha hb hf.1 hf.2.1 hf.2.2 hs ht hl j
  refine ⟨fun i => ?_,C,hC,fun i z => ?_⟩
  · rw [piece_eq P Q α β f i s t]
    exact contDiff_const.smul (h i)
  rw [piece_eq P Q α β f i s t,iteratedFDeriv_const_smul_apply
    ((h i).of_le (by simp)).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (h' i z) (norm_nonneg _)

lemma piece_basic (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (hf : Good P Q f) (j : ℕ) :
    (∀ i, ContDiff ℝ ∞ (piece P Q α β f i)) ∧
    ∀ i, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (piece P Q α β f i) z‖ ≤ B := by
  obtain ⟨h,C,_,hc⟩ := pieceBound P Q ha hb hf j 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  exact ⟨h,fun i => ⟨_,hc i⟩⟩

lemma shiftFactor (i : Idx) (s t : ℝ) (a b : ℕ) :
    ‖factor x w y n k (s-a) (t-b) i‖ =
      ‖factor x w y n k s t i‖ * ((R i ^ a * S i ^ b)⁻¹) := by
  have hr := zero_lt_one.trans_le (r1 i)
  have ht := zero_lt_one.trans_le (s1 i)
  simp only [factor,norm_mul,Complex.norm_real,Real.rpow_sub hr,Real.rpow_sub ht,
    Real.rpow_natCast,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg hr.le _)),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) (pow_nonneg ht.le _))]
  rw [mul_inv]
  simp only [div_eq_mul_inv]
  ring

def Gain (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
    (f : Param x w y n k → ℂ) :=
  (∀ p ∈ tsupport f, MatchingDecay.gradient (decayPatch P Q) p ≠ 0) ∨
  (∀ p ∈ tsupport f, rapidLeft P p) ∨ (∀ p ∈ tsupport f, rapidRight Q p)

lemma gainPowers (hf : Good P Q f) (hg : Gain P Q f) (m : ℕ) :
    ∃ a b M : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    (orderOf P - a = orderOf P ∨ ∀ p ∈ tsupport f, MatchingDecay.left p ∉ phaseEssentialSupport P.a) ∧
    (orderOf Q - b = orderOf Q ∨ ∀ p ∈ tsupport f, MatchingDecay.right p ∉ phaseEssentialSupport Q.a) ∧
    (M = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ tsupport f, c ≤ ‖MatchingDecay.gradient (decayPatch P Q) p‖) ∧
    ∀ i : Idx, ∀ z u, (ratio i,z,u) ∈ tsupport f →
      rate i ^ m ≤ D * (R i ^ a * S i ^ b) * rate i ^ M := by
  have hk := hf.2.1.isCompact
  rcases hg with h|h|h
  · refine ⟨0,0,m,1,zero_le_one,Or.inl (by simp),Or.inl (by simp),Or.inr ?_,by simp⟩
    exact hk.exists_forall_le'
      (fun p hp => (MatchingDecay.grad_smooth (hf.2.2 p hp)).continuousAt.norm.continuousWithinAt)
      (fun p hp => norm_pos_iff.mpr (h p hp))
  · obtain ⟨c,hc,hl⟩ := hk.exists_forall_le' continuous_fst.continuousOn (fun p hp => (h p hp).1)
    refine ⟨m,0,0,c⁻¹ ^ m,by positivity,Or.inr (fun p hp e => (h p hp).2 (subset_closure e)),
      Or.inl (by simp),Or.inl rfl,?_⟩
    intro i z u hp
    simp only [pow_zero,mul_one,← mul_pow]
    have hr := zero_lt_one.trans_le (rate1 i)
    exact pow_le_pow_left₀ hr.le ((le_inv_mul_iff₀ hc).mpr ((le_div_iff₀ hr).mp (hl _ hp))) _
  · obtain ⟨c,hc,hl⟩ := hk.exists_forall_le'
      ((continuous_const (y := (1:ℝ))).sub continuous_fst).continuousOn (fun p hp => (h p hp).1)
    refine ⟨0,m,0,c⁻¹ ^ m,by positivity,Or.inl (by simp),
      Or.inr (fun p hp e => (h p hp).2 (subset_closure e)),Or.inl rfl,?_⟩
    intro i z u hp
    simp only [pow_zero,one_mul,mul_one,← mul_pow]
    have hr := zero_lt_one.trans_le (rate1 i)
    apply pow_le_pow_left₀ hr.le
    rw [le_inv_mul_iff₀ hc,← le_div_iff₀ hr]
    have e : 1 - ratio i = S i / rate i := by
      unfold MatchingDecay.ratio
      field_simp
      unfold MatchingDecay.rate
      ring
    rw [← e]
    exact hl _ hp

theorem pieceSummable (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (hf : Good P Q f) (hg : Gain P Q f) (j : ℕ) :
    ∃ B : Idx → ℝ, Summable B ∧ ∀ i z, ‖iteratedFDeriv ℝ j (piece P Q α β f i) z‖ ≤ B i := by
  apply (MatchingDecay.smooth_sum _ (piece_basic P Q ha hb hf 0).1 ?_).1 j
  intro d N
  obtain ⟨l,A,hA,ha'⟩ := factor_poly x w y n k (orderOf P) (orderOf Q)
  obtain ⟨a,b,M,D,hD,hs,ht,hl,hg'⟩ := gainPowers P Q hf hg (l+d+N)
  obtain ⟨_,C,hC,hc⟩ := pieceBound P Q ha hb hf d M hs ht hl
  refine ⟨A*C*D,by positivity,?_⟩
  intro i z
  have hr := zero_lt_one.trans_le (rate1 i)
  have hh := zero_lt_one.trans_le (r1 i)
  have ht' := zero_lt_one.trans_le (s1 i)
  by_cases h : ∃ z u, (ratio i,z,u) ∈ tsupport f
  · obtain ⟨z',u,hu⟩ := h
    have e := hg' i z' u hu
    rw [pow_add,pow_add] at e
    apply (hc i z).trans
    rw [shiftFactor]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha' i)
      (by positivity : 0 ≤ (R i ^ a * S i ^ b)⁻¹)) (by positivity)).trans
    change _ ≤ _ * (rate i ^ N)⁻¹
    have h' := mul_le_mul_of_nonneg_left e (mul_nonneg hA hC)
    field_simp
    linarith only [h']
  · push Not at h
    have e : piece P Q α β f i = 0 := by
      funext z
      simp only [piece,part,Pi.smul_apply,Pi.zero_apply]
      have he (u : Fiber y n k) : f (ratio i,z,u) = 0 :=
        image_eq_zero_of_notMem_tsupport (h z u)
      simp [waveAmp,he]
    rw [e,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    change 0 ≤ _ * (rate i ^ N)⁻¹
    positivity

lemma localize {K O : Set (Param x w y n k)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, MatchingDecay.valid (decayPatch P Q) p)
    (ho : IsOpen O) {F : Param x w y n k → ℂ}
    (hs : ∀ p, MatchingDecay.valid (decayPatch P Q) p → ContDiffAt ℝ ∞ F p)
    (h : K ∩ tsupport F ⊆ O) :
    ∃ f, Good P Q f ∧ tsupport f ⊆ O ∧ Set.EqOn f F K := by
  let D := MatchingDecay.domain (decayPatch P Q)
  have hd := (MatchingDecay.domain_open (decayPatch P Q)).inter ho
  obtain ⟨T,ht,h₁,h₂⟩ := exists_compact_between (hk.inter_right (isClosed_tsupport F))
    hd (fun p hp => ⟨hv p hp.1,h hp⟩)
  obtain ⟨g,hg,hu,hg'⟩ := separate (hk.inter_right (isClosed_tsupport F)) isOpen_interior
    isOpen_empty (Set.Subset.trans h₁ Set.subset_union_left)
  have inc : tsupport (g * F) ⊆ T :=
    tsupport_mul_subset_left.trans (hu.trans interior_subset)
  refine ⟨g * F,⟨contDiff_iff_contDiffAt.mpr ?_,ht.of_isClosed_subset (isClosed_tsupport _) inc,
    fun p hp => (h₂ (inc hp)).1⟩,fun _ hp => (h₂ (inc hp)).2,?_⟩
  · intro p
    by_cases hp : p ∈ tsupport (g * F)
    · exact hg.contDiffAt.mul (hs p (h₂ (inc hp)).1)
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  intro p hp
  by_cases he : F p = 0
  · simp [he]
  have hz : 1 - g p = 0 := image_eq_zero_of_notMem_tsupport
    (f := fun p => 1 - g p) (x := p) (fun h' => hg' ⟨⟨hp,subset_tsupport F he⟩,h'⟩)
  simp [(sub_eq_zero.mp hz).symm]

lemma Good.mul {P : FioLimits.Patch U V n} {Q : FioLimits.Patch V W k}
    (h : Good P Q f) {g} (hg : ContDiff ℝ ∞ g) : Good P Q (f * g) :=
  ⟨h.1.mul hg,h.2.1.mul_right,fun p hp => h.2.2 p (tsupport_mul_subset_left hp)⟩

theorem splitSupport {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ}
    (hm : ∀ q, Relevant P Q L b q → ∀ᶠ u in 𝓝 q, ∑ i, ψ i u = 1)
    {D : Set (Point x w n k y)} (hw : ∀ a, Window D (ψ a))
    {K : Set (Param x w y n k)} (hk : IsCompact K)
    (ht : ∀ p ∈ K, p.1 ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ p ∈ K, MatchingDecay.valid (decayPatch P Q) p)
    : ∃ f g r, Good P Q f ∧ Good P Q g ∧ Good P Q r ∧
      Gain P Q f ∧ Gain P Q g ∧ Gain P Q r ∧ Set.EqOn (f + g + r) (remainder L b ψ) K := by
  let A := {p | MatchingDecay.gradient (decayPatch P Q) p ≠ 0}
  have hb : IsOpen {p : Param x w y n k | rapidLeft P p} :=
    (isOpen_lt continuous_const continuous_fst).inter (isClosed_closure.isOpen_compl.preimage
      (show Continuous (MatchingDecay.left (w := w) (m := k) (x := x) (y := y) (n := n)) by
        unfold MatchingDecay.left; fun_prop))
  have hd : IsOpen {p : Param x w y n k | rapidRight Q p} :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_fst)).inter
      (isClosed_closure.isOpen_compl.preimage
      (show Continuous (MatchingDecay.right (w := w) (m := k) (x := x) (y := y) (n := n)) by
        unfold MatchingDecay.right; fun_prop))
  have h : K ∩ tsupport (remainder L b ψ) ⊆ interior A ∪ ({p | rapidLeft P p} ∪ {p | rapidRight Q p}) := by
    intro p hp
    rcases alternative P Q L b hm (ht p hp.1) (hv p hp.1) hp.2 with h|h
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr
        ((MatchingDecay.grad_smooth (hv p hp.1)).continuousAt (isOpen_ne_fun
          continuous_id continuous_const |>.mem_nhds h)))
    exact Or.inr h
  obtain ⟨u,hu,hsub,heq⟩ := localize P Q hk hv (isOpen_interior.union (hb.union hd))
    (fun _ h' => remainder_smooth P Q L b hw h') h
  obtain ⟨f,g,r,hf,hg,hr,he,ha,hb',hd'⟩ := partition hu.2.1.isCompact isOpen_interior hb hd hsub
  refine ⟨u*f,u*g,u*r,hu.mul hf,hu.mul hg,hu.mul hr,Or.inl ?_,Or.inr (Or.inl ?_),
    Or.inr (Or.inr ?_),?_⟩
  · exact fun p hp => interior_subset (ha ⟨tsupport_mul_subset_left hp,tsupport_mul_subset_right hp⟩)
  · exact fun p hp => hb' ⟨tsupport_mul_subset_left hp,tsupport_mul_subset_right hp⟩
  · exact fun p hp => hd' ⟨tsupport_mul_subset_left hp,tsupport_mul_subset_right hp⟩
  intro p hp
  simp only [Pi.add_apply,Pi.mul_apply,← mul_add,he,mul_one,heq hp]

def integrand (α : E n → ℂ) (β : E k → ℂ) (f : Param x w y n k → ℂ)
    (i : Idx) (z : Base x w) (u : Fiber y n k) :=
  waveAmp (MatchingDecay.combined (decayPatch P Q)) (rate i)
    (fun v => f v * scaledWeights P Q α β 0 0 i v) (ratio i,z,u)

lemma integrablePiece (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (hf : Good P Q f) (i : Idx) (z : Base x w) :
    Integrable (integrand P Q α β f i z) := by
  obtain ⟨φ,hφ,hφ'⟩ := extendCombined P Q hf.2.1.isCompact hf.2.2
  let g := f * scaledWeights P Q α β 0 0 i
  have hg : ContDiff ℝ ∞ g := hf.1.mul (scaledSmooth P Q ha hb 0 0 i)
  have hk : HasCompactSupport g := hf.2.1.mul_right
  have hw := waveSmooth hφ (rate i) hg
  have hc : HasCompactSupport (waveAmp φ (rate i) g) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  have eq : integrand P Q α β f i z = fun u => waveAmp φ (rate i) g (ratio i,z,u) := by
    funext u
    by_cases h : (ratio i,z,u) ∈ tsupport f
    · simp only [integrand,waveAmp,(hφ' _ h).self_of_nhds,g,Pi.mul_apply]
    simp [integrand,waveAmp,g,image_eq_zero_of_notMem_tsupport h]
  rw [eq]
  exact FioLimits.sliceInt volume (hw.continuous.comp (continuous_const.prodMk continuous_id))
    (FioLimits.sliceSupport hc.isCompact Set.Subset.rfl (ratio i)) z

lemma Good.add {P : FioLimits.Patch U V n} {Q : FioLimits.Patch V W k} {g}
    (hf : Good P Q f) (hg : Good P Q g) : Good P Q (f + g) := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
  intro p hp
  exact (tsupport_add f g hp).elim (hf.2.2 p) (hg.2.2 p)

lemma piece_add (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    {g} (hf : Good P Q f) (hg : Good P Q g) (i : Idx) :
    piece P Q α β (f+g) i = piece P Q α β f i + piece P Q α β g i := by
  funext z
  have e : integrand P Q α β (f+g) i z =
      integrand P Q α β f i z + integrand P Q α β g i z := by
    funext u
    simp [integrand,waveAmp,add_mul,mul_add]
  change factor x w y n k 0 0 i • (∫ u, integrand P Q α β (f+g) i z u) =
    factor x w y n k 0 0 i • (∫ u, integrand P Q α β f i z u) +
    factor x w y n k 0 0 i • (∫ u, integrand P Q α β g i z u)
  rw [e,integral_add' (integrablePiece P Q ha hb hf i z) (integrablePiece P Q ha hb hg i z),
    smul_add]

lemma dilate {d : ℕ} (F : E d → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ v, F v) = ((r^d : ℝ) : ℂ) * ∫ v, F (r • v) := by
  simpa [smul_inv_smul₀ hr.ne',E,Complex.real_smul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E d))
      (fun v => F (r • v)) hr.le

lemma doubleDilate (F : E n → E k → ℂ) (i : Idx) :
    (∫ v, ∫ u, F v u) = ((R i ^ n * S i ^ k : ℝ) : ℂ) *
      ∫ v, ∫ u, F (R i • v) (S i • u) := by
  rw [dilate _ (zero_lt_one.trans_le (r1 i)),Complex.ofReal_mul,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  exact dilate _ (zero_lt_one.trans_le (s1 i))

def advance (i : Idx) : Idx := (i.1+1,i.2+1)

def physical {l : ℕ} (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
    (i : Idx) (p : Param x w y n k) :=
  let q := rate i • (chart L b p).2
  1 - χ q * ∑ a, ψ a (p.2.1,q)

lemma band_piece (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    {l : ℕ} (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
    (i : Idx) (hf : Good P Q f)
    (he : ∀ z u, weights P Q α β (R i) (S i) (ratio i,z,u) ≠ 0 →
      MatchingDecay.valid (decayPatch P Q) (ratio i,z,u) ∧
      f (ratio i,z,u) = physical L b χ ψ i (ratio i,z,u)) :
    bandIntegral P Q L b χ ψ α β (advance i) = piece P Q α β f i := by
  funext z
  have hi := integrablePiece P Q ha hb hf i z
  have eq : piece P Q α β f i z =
      (phaseFactor (x+w) (n+k+y) * ((R i ^ n * S i ^ k : ℝ) : ℂ)) *
        ∫ v, ∫ u, ∫ t, integrand P Q α β f i z (t,v,u) := by
    change factor x w y n k 0 0 i * (∫ u, integrand P Q α β f i z u) = _
    erw [integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
    simp only [factor,Real.rpow_zero,Complex.ofReal_one,mul_one,
      (Matching.normalization x y w n k 0 0).2]
  rw [eq,bandIntegral,doubleDilate _ i,← mul_assoc]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with t
  let p := (ratio i,z,t,v,u)
  have es : scaledWeights P Q α β 0 0 i p = weights P Q α β (R i) (S i) p := by
    simp [scaledWeights,weights,normalizedWeight,FioLimits.renorm,FioLimits.shellWeight,
      FioLimits.dil]
  simp only [advance,MatchingDecay.R,MatchingDecay.S,increment_scaled]
  change _ = waveAmp _ _ (fun q => f q * scaledWeights P Q α β 0 0 i q) p
  rw [waveAmp,es]
  by_cases h : weights P Q α β (R i) (S i) p = 0
  · rw [h,mul_zero,mul_zero]
    simp only [weights,FioLimits.shellWeight,p,MatchingDecay.left,MatchingDecay.right,
      MatchingDecay.R,MatchingDecay.S,mul_eq_zero] at h
    rcases h with (h|h)|(h|h) <;> simp [h]
  obtain ⟨hv,heq⟩ := he z (t,v,u) h
  have hn : n ≠ 0 := by
    intro e
    subst n
    exact (P.rep.2.1.1.1.2 _ hv.1).1 (Subsingleton.elim _ _)
  have hk : k ≠ 0 := by
    intro e
    subst k
    exact (Q.rep.2.1.1.1.2 _ hv.2).1 (Subsingleton.elim _ _)
  have e := MatchingDecay.phase_identity i z (t,v,u) hv
  have hq := chart_scaled L b i z (t,v,u)
  simp only [MatchingDecay.R,MatchingDecay.S] at hq e
  simp only [ite_eq_right hn,ite_eq_right hk,p,heq,physical,weights,FioLimits.shellWeight,
    MatchingDecay.left,MatchingDecay.right,MatchingDecay.R,MatchingDecay.S,hq,
    mul_assoc Complex.I,← Complex.ofReal_mul,e]
  simp only [decayPatch]
  ring

lemma physical_smooth {D : Set (Point x w n k y)}
    {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ} (hw : ∀ a, Window D (ψ a))
    {χ : E (n+k+y) → ℂ} (hχ : SymbolCutoff χ) (i : Idx)
    {p : Param x w y n k} (hv : MatchingDecay.valid (decayPatch P Q) p) :
    ContDiffAt ℝ ∞ (physical L b χ ψ i) p := by
  have ht := contDiffAt_const (c := rate i) |>.smul (chart_smooth P Q L b hv).snd
  apply contDiffAt_const.sub
  apply ContDiffAt.mul (hχ.1.contDiffAt.comp p ht)
  apply ContDiffAt.sum
  intro a _
  exact ((hw a).2.1.contDiffAt (continuous_snd.continuousAt.eventually_ne
    (smul_ne_zero (zero_lt_one.trans_le (rate1 i)).ne' (chart_ne P Q L b hv)))).comp p
    (contDiffAt_snd.fst.prodMk ht)

def Estimated {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Idx → X → ℂ) (j : ℕ) :=
  (∀ i, ContDiff ℝ ∞ (F i)) ∧
  ∃ B : Idx → ℝ, Summable B ∧ ∀ i z, ‖iteratedFDeriv ℝ j (F i) z‖ ≤ B i

lemma Estimated.add {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : Idx → X → ℂ} {j : ℕ} (h : Estimated F j) (h' : Estimated G j) :
    Estimated (fun i => F i + G i) j := by
  obtain ⟨a,B,hB,hb⟩ := h
  obtain ⟨b,C,hC,hc⟩ := h'
  refine ⟨fun i => (a i).add (b i),_,hB.add hC,fun i z => ?_⟩
  rw [iteratedFDeriv_add_apply ((a i).of_le (by simp)).contDiffAt
    ((b i).of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hb i z) (hc i z))

lemma restore {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Idx → X → ℂ) (j M : ℕ) {G : Idx → X → ℂ} (h : Estimated G j)
    (he : ∀ i, M ≤ i.1 ∨ M ≤ i.2 → F (advance i) = G i)
    (hf : ∀ i, ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (F (advance i)) z‖ ≤ A) :
    ∃ B : Idx → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ p : Idx, 0 < p.1 → 0 < p.2 → ∀ z, ‖iteratedFDeriv ℝ j (F p) z‖ ≤ B p := by
  obtain ⟨B,hB,hb⟩ := h.2
  choose A ha using hf
  let D : Idx → ℝ := fun i => if i.1 < M ∧ i.2 < M then A i else 0
  have hd : Summable D := by
    apply summable_of_ne_finset_zero (s := Finset.range M ×ˢ Finset.range M)
    intro i hi
    exact ite_eq_right (by simpa only [Finset.mem_product,Finset.mem_range] using hi)
  have hi : Function.Injective advance := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [advance] using h
  have hu := (summable_extend_zero hi).mpr (hB.add hd)
  refine ⟨_,hu.norm,fun p => norm_nonneg _,?_⟩
  rintro ⟨_|a,_|b⟩ hp hq z <;> try simp at hp hq
  let i : Idx := (a,b)
  change ‖iteratedFDeriv ℝ j (F (advance i)) z‖ ≤ ‖Function.extend advance (B+D) 0 (advance i)‖
  rw [hi.extend_apply,Pi.add_apply]
  apply le_trans _ (Real.le_norm_self _)
  by_cases h : i.1 < M ∧ i.2 < M
  · rw [show D i = A i from ite_eq_left h]
    exact (ha i z).trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hb i z)))
  rw [show D i = 0 from ite_eq_right h,add_zero,he i (by omega)]
  exact hb i z

end JointExpansions.AN19.Composition.Dyadic.Interior

namespace JointExpansions.AN19.Composition.Dyadic
open Interior
open MatchingDecay (ratio ratio_mem R S r1 s1 Idx)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem interior_bound_conditional : Expected.interior := by
  intro x y w n k U V W P Q L b D e Λ hD l ψ hw hm α β χ ha hb hχ j
  obtain ⟨K,hk,hv,hs⟩ := commonCarrier P Q ha hb
  have valid := fun p hp => (hv p hp).2
  have inc (i : Idx) (z : MatchingDecay.Base x w) (u : MatchingDecay.Fiber y n k)
      (h : weights P Q α β (R i) (S i) (ratio i,z,u) ≠ 0) : (ratio i,z,u) ∈ K :=
    hs _ _ (zero_lt_one.trans_le (r1 i)) (zero_lt_one.trans_le (s1 i)) _
      (ratio_mem i) (subset_tsupport _ h)
  obtain ⟨M,hM⟩ := eventually_normalized P Q L b hD.cone hw hχ hk valid
  obtain ⟨f,g,r,hf,hg,hr,af,ag,ar,he⟩ :=
    splitSupport P Q L b hm hw hk (fun p hp => (hv p hp).1) valid
  have est (u) (hu : Good P Q u) (au : Gain P Q u) : Estimated (piece P Q α β u) j :=
    ⟨(piece_basic P Q ha hb hu j).1,pieceSummable P Q ha hb hu au j⟩
  apply restore _ j M (((est f hf af).add (est g hg ag)).add (est r hr ar))
  · intro i hi
    rw [← piece_add P Q ha hb hf hg,← piece_add P Q ha hb (hf.add hg) hr]
    apply band_piece P Q L b ha hb χ ψ i ((hf.add hg).add hr)
    intro z u h
    have hu := inc i z u h
    have e' := hM i hi z u hu
    dsimp only at e'
    rw [chart_scaled] at e'
    exact ⟨valid _ hu,(he hu).trans e'.symm⟩
  intro i
  obtain ⟨u,hu,_,heq⟩ := localize P Q hk valid isOpen_univ
    (fun p hp => physical_smooth P Q L b hw hχ i hp) (Set.subset_univ _)
  rw [band_piece P Q L b ha hb χ ψ i hu (fun z v h =>
    ⟨valid _ (inc i z v h),heq (inc i z v h)⟩)]
  exact (piece_basic P Q ha hb hu j).2 i

end JointExpansions.AN19.Composition.Dyadic

theorem _root_.«JointExpansions».«AN19».«Composition».«Dyadic».«interior_bound» : _root_.«JointExpansions».«AN19».«Composition».«Dyadic».«Expected».«interior» :=
  @_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«interior_bound_conditional»
