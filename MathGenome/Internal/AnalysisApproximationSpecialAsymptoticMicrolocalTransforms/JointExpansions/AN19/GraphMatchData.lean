import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphMatchData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.GraphMatchData
open Matching
variable {n N M : ℕ}
set_option maxHeartbeats 800000
abbrev Rel (n m : ℕ) := (E n × (E n →L[ℝ] ℝ)) × (E m × (E m →L[ℝ] ℝ))
def lift (P : Global n N) (q : Leg n n N) : Rel n n :=
  ((q.1.1, fderiv ℝ (fun x => P.φ ((x,q.1.2),q.2)) q.1.1),
   (q.1.2,-fderiv ℝ (fun y => P.φ ((q.1.1,y),q.2)) q.1.2))
def unitRay (q : (E n × E n) × E N) := (q.1, ‖q.2‖⁻¹ • q.2)

lemma ray_scale (q : (E n × E n) × E N) {r : ℝ} (hr : 0 < r) :
    unitRay (q.1,r • q.2) = unitRay q := by
  simp [unitRay,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_inv_rev,smul_smul,
    hr.ne']

lemma partial_zero {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : Z → ℂ} {q : Z} (h : q ∉ tsupport a) (v : List Z) : partials v a q = 0 := by
  induction v generalizing q with
  | nil => exact image_eq_zero_of_notMem_tsupport h
  | cons x v ih =>
    have e : partials v a =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds h] with p hp
      exact ih hp
    change fderiv ℝ (partials v a) q x = 0
    rw [e.fderiv_eq]
    simp

lemma essential_ray {a : (E n × E n) × E N → ℂ} {K : Set ((E n × E n) × E N)}
    (hk : IsCompact K) (ha : ∀ q ∈ tsupport a, q.2 ≠ 0 → unitRay q ∈ K)
    {q} (hq : q ∈ phaseEssentialSupport a) : unitRay q ∈ K := by
  by_contra hn
  let V := {p : (E n × E n) × E N | p.2 ≠ 0 ∧ unitRay p ∉ K}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have ht := (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp.1
    have hc : ContinuousAt unitRay p :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hp.1)).smul
        continuousAt_snd)
    exact inter_mem ht (hc (hk.isClosed.isOpen_compl.mem_nhds hp.2))
  apply hq.2
  refine ⟨V,⟨ho,?_⟩,⟨hq.1,hn⟩,?_⟩
  · intro p hp
    exact ⟨hp.1,fun r hr => ⟨smul_ne_zero hr.ne' hp.1,by rw [ray_scale p hr]; exact hp.2⟩⟩
  · intro m v w
    refine ⟨0,le_rfl,fun p hp => ?_⟩
    have hs : p ∉ tsupport a := fun h => hp.1.2 (ha p h hp.1.1)
    rw [partial_zero hs,norm_zero,zero_mul]

variable (P : Global n N)

def locus := criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a

lemma scale_locus {q} (h : q ∈ locus P) {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ locus P := by
  refine ⟨(( (phaseGeometry P.rep.2.1).2.2.2 q h.1).2.2.2.1 r hr).1,
    smul_ne_zero hr.ne' h.2.1,?_⟩
  rintro ⟨V,hV,hq,hb⟩
  have e := (hV.2 _ hq).2 r⁻¹ (inv_pos.mpr hr)
  apply h.2.2
  exact ⟨V,hV,by simpa [inv_smul_smul₀ hr.ne'] using e,hb⟩

lemma closed_locus {q} (hq : q ∈ P.Ω) (hc : q ∈ closure (locus P)) :
    q ∈ locus P := by
  obtain ⟨hg,he,_⟩ := phaseGeometry P.rep.2.1
  refine ⟨?_,(P.rep.2.1.1.1.2 _ hq).1,?_⟩
  · rw [he]
    refine ⟨hq,?_⟩
    by_contra hn
    have nh := (hg.continuousOn.continuousAt (P.rep.2.1.1.1.1.mem_nhds hq))
      (isClosed_singleton.isOpen_compl.mem_nhds hn)
    obtain ⟨p,hp,hp'⟩ := mem_closure_iff_nhds.mp hc _ nh
    have hm := hp'.1
    rw [he] at hm
    exact hp hm.2
  · rintro ⟨V,hV,hv,hb⟩
    obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp hc V hV.1 hv
    exact hp'.2.2 ⟨V,hV,hp,hb⟩

open private baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

def twist (p : (E n × E n) × ((E n × E n) →L[ℝ] ℝ)) : Rel n n :=
  ((p.1.1,p.2.comp (ContinuousLinearMap.inl ℝ _ _)),
   (p.1.2,-p.2.comp (ContinuousLinearMap.inr ℝ _ _)))

lemma lift_eq {q} (hq : q ∈ P.Ω) : lift P q = twist (phaseLift P.φ q) := by
  have hd := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  unfold lift twist
  rw [baseEq P.rep.2.1.1 hq]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (congrArg Neg.neg ?_))
  · exact (hd.comp q.1.1 ((hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.1))).fderiv
  · exact (hd.comp q.1.2 ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.2))).fderiv

lemma lift_cont : ContinuousOn (lift P) P.Ω := by
  have h : Continuous (@twist n) := by
    unfold twist
    exact (continuous_fst.fst.prodMk (continuous_snd.clm_comp continuous_const)).prodMk
      (continuous_fst.snd.prodMk (continuous_snd.clm_comp continuous_const).neg)
  exact (h.comp_continuousOn (phaseGeometry P.rep.2.1).2.2.1.continuousOn).congr
    (fun _ hq => lift_eq P hq)

def resize (r : ℝ) (c : Rel n n) : Rel n n :=
  ((c.1.1,r • c.1.2),(c.2.1,r • c.2.2))

lemma scale_lift {q} (h : q ∈ locus P) {r : ℝ} (hr : 0 < r) :
    lift P (q.1,r • q.2) = resize r (lift P q) := by
  obtain ⟨hm,he⟩ := ((phaseGeometry P.rep.2.1).2.2.2 q h.1).2.2.2.1 r hr
  rw [lift_eq P hm.1,lift_eq P h.1.1,he]
  simp [twist,resize,phaseLift,ContinuousLinearMap.smul_comp]

lemma compact_slice : ∃ K, IsCompact K ∧ K ⊆ locus P ∧
    ∀ q ∈ locus P, unitRay q ∈ K := by
  obtain ⟨K,hk,hs,ha⟩ := P.rep.2.2.1
  refine ⟨K ∩ closure (locus P),hk.inter_right isClosed_closure,
    fun q h => closed_locus P (hs h.1) h.2,fun q h => ?_⟩
  exact ⟨essential_ray hk ha h.2,subset_closure
    (scale_locus P h (inv_pos.mpr (norm_pos_iff.mpr h.2.1)))⟩

variable (Q : Global n M) (L : Coordinates N M n)
open private unpackSmooth decode_scale radpos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

lemma splitVol (a b d : ℕ) (hd : d = a+b) :
    ∃ A : E d ≃L[ℝ] E a × E b, MeasurePreserving A volume volume := by
  let W := WithLp 2 (E a × E b)
  let B := WithLp.prodContinuousLinearEquiv 2 ℝ (E a) (E b)
  have e : d = Module.finrank ℝ W := by
    rw [B.toLinearEquiv.finrank_eq]
    simp [E,hd]
  let A : E d ≃ₗᵢ[ℝ] W := by rw [e]; exact (stdOrthonormalBasis ℝ W).repr.symm
  exact ⟨A.toContinuousLinearEquiv.trans B,(WithLp.volume_preserving_ofLp (E a) (E b)).comp A.measurePreserving⟩

lemma coordinates (N M n : ℕ) :
    ∃ L : Coordinates N M n, MeasurePreserving L volume volume := by
  obtain ⟨A,hA⟩ := splitVol N (M+n) (N+M+n) (Nat.add_assoc ..)
  obtain ⟨B,hB⟩ := splitVol M n (M+n) rfl
  exact ⟨A.trans ((ContinuousLinearEquiv.refl ℝ (E N)).prodCongr B),
    ((MeasurePreserving.id volume).prod hB).comp hA⟩

def region (A : Set (Leg n n N)) (B : Set (Leg n n M)) :=
  {q : Point n n N M n | left L 0 q ∈ A ∧ right L 0 q ∈ B}

lemma region_cone {A : Set (Leg n n N)} {B : Set (Leg n n M)}
    (hA : PhaseCone A) (hB : PhaseCone B) : PhaseCone (region L A B) := by
  have nz (q) (h : q ∈ region L A B) : (L q.2).1 ≠ 0 := (hA.2 _ h.1).1
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro q h
    have d := ((unpackSmooth L 0 (nz q h)).comp q contDiffAt_snd).continuousAt
    have dl : ContinuousAt (left L 0 : Point n n N M n → _) q :=
      (continuousAt_fst.fst.prodMk d.snd.snd).prodMk d.fst
    have dr : ContinuousAt (right L 0 : Point n n N M n → _) q :=
      (d.snd.snd.prodMk continuousAt_fst.snd).prodMk d.snd.fst
    exact inter_mem (dl (hA.1.mem_nhds h.1)) (dr (hB.1.mem_nhds h.2))
  intro q h
  refine ⟨fun e => nz q h (by simp [e]),fun r hr => ?_⟩
  constructor
  · simpa only [left,map_smul,Prod.smul_fst,decode_scale _ _ hr] using (hA.2 _ h.1).2 r hr
  · simpa only [right,map_smul,Prod.smul_snd,Prod.smul_fst,decode_scale _ _ hr] using
      (hB.2 _ h.2).2 r hr

lemma raySmooth {p : Leg n n N} (h : p.2 ≠ 0) : ContDiffAt ℝ ∞ unitRay p :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul
    contDiffAt_snd)

lemma ray_mem {A : Set (Leg n n N)} (ha : PhaseCone A) {p} (h : p ∈ A) :
    unitRay p ∈ A := (ha.2 p h).2 _ (inv_pos.mpr (norm_pos_iff.mpr (ha.2 p h).1))

def point (z : E n × E n) (u : Block N M n) : Point n n N M n :=
  (z,L.symm (encode 0 u))

lemma point_legs (z : E n × E n) (u : Block N M n) (hu : u.1 ≠ 0) :
    left L 0 (point L z u) = ((z.1,u.2.2),u.1) ∧
    right L 0 (point L z u) = ((u.2.2,z.2),u.2.1) := by
  simp only [left,right,point,ContinuousLinearEquiv.apply_symm_apply,
    (change 0 u (radpos hu)).1]
  exact ⟨rfl,rfl⟩

lemma point_scale (z : E n × E n) (u : Block N M n) {r : ℝ} (hr : 0 < r) :
    point L z (r • u.1,r • u.2.1,u.2.2) = (z,r • (point L z u).2) := by
  unfold point
  rw [← map_smul]
  simp only [encode,radius,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
    ← mul_add, Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le,mul_smul,Prod.smul_mk]

def middle (first : Bool) (p : Leg n n N) :=
  if first then (lift P p).2.2 else (lift P p).1.2

lemma middle_ne (i) {p} (h : p ∈ locus P) : middle P i p ≠ 0 := by
  cases i
  · exact (P.legs p h).1
  · exact neg_ne_zero.mpr (P.legs p h).2

lemma middle_slice (i) : ∃ K, IsCompact K ∧ K ⊆ locus P ∧ ∀ p ∈ locus P,
    (p.1,‖middle P i p‖⁻¹ • p.2) ∈ K := by
  obtain ⟨K,hk,hs,he⟩ := compact_slice P
  let f := fun p : Leg n n N => (p.1,‖middle P i p‖⁻¹ • p.2)
  have pos (p) (h : p ∈ locus P) := norm_pos_iff.mpr (middle_ne P i h)
  refine ⟨f '' K,hk.image_of_continuousOn ?_,Set.image_subset_iff.mpr
    (fun p hp => scale_locus P (hs hp) (inv_pos.mpr (pos p (hs hp)))),?_⟩
  · have c : ContinuousOn (middle P i) K := by
      have d := (lift_cont P).mono (show K ⊆ P.Ω from fun p hp => (hs hp).1.1)
      cases i
      · exact d.fst.snd
      · exact d.snd.snd
    exact continuousOn_fst.prodMk ((c.norm.inv₀ (fun p hp => (pos p (hs hp)).ne')).smul
      continuousOn_snd)
  intro p hp
  refine ⟨unitRay p,he p hp,?_⟩
  have hr := inv_pos.mpr (norm_pos_iff.mpr hp.2.1)
  have eq : middle P i (unitRay p) = ‖p.2‖⁻¹ • middle P i p := by
    unfold middle unitRay
    rw [scale_lift P hp hr]
    cases i <;> rfl
  unfold f
  rw [eq]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_inv_rev,unitRay,
    mul_smul,inv_smul_smul₀ hr.ne']

lemma compact_matches : ∃ K, IsCompact K ∧ K ⊆ region L P.Ω Q.Ω ∧
    ∀ z u, activeMatch P Q z u → unitRay (point L z u) ∈ K := by
  obtain ⟨A,ha,sa,ea⟩ := middle_slice P true
  obtain ⟨B,hb,sb,eb⟩ := middle_slice Q false
  let T := (A ×ˢ B) ∩ {p | p.1.1.2 = p.2.1.1}
  have ht : IsCompact T := (ha.prod hb).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  let F := fun p : Leg n n N × Leg n n M =>
    point L (p.1.1.1,p.2.1.2) (p.1.2,p.2.2,p.1.1.2)
  have cf : Continuous F := by unfold F point encode radius; fun_prop
  have hc := region_cone L P.rep.2.1.1.1 Q.rep.2.1.1.1
  have hs (p) (hp : p ∈ T) : F p ∈ region L P.Ω Q.Ω := by
    obtain ⟨h₁,h₂⟩ := point_legs L (p.1.1.1,p.2.1.2) (p.1.2,p.2.2,p.1.1.2)
      (sa hp.1.1).2.1
    constructor
    · rw [show left L 0 (F p) = _ from h₁]
      exact (sa hp.1.1).1.1
    · rw [show right L 0 (F p) = _ from h₂,show p.1.1.2 = p.2.1.1 from hp.2]
      exact (sb hp.1.2).1.1
  refine ⟨(unitRay ∘ F) '' T,ht.image_of_continuousOn (fun p hp =>
    ((raySmooth (hc.2 _ (hs p hp)).1).continuousAt.comp cf.continuousAt).continuousWithinAt),
    Set.image_subset_iff.mpr (fun p hp => ray_mem hc (hs p hp)),?_⟩
  intro z u h
  let a := ((z.1,u.2.2),u.1)
  let b := ((u.2.2,z.2),u.2.1)
  have e : middle P true a = middle Q false b := neg_eq_iff_eq_neg.mpr h.2.2
  have ha' := ea a h.1
  rw [e] at ha'
  let r := ‖middle Q false b‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (middle_ne Q false h.2.1))
  refine ⟨((a.1,r • a.2),(b.1,r • b.2)),⟨⟨ha',eb b h.2.1⟩,rfl⟩,?_⟩
  change unitRay (point L z (r • u.1,r • u.2.1,u.2.2)) = _
  rw [point_scale L z u hr]
  exact ray_scale (point L z u) hr

lemma mask : ∃ ψ : Point n n N M n → ℂ,
    ContDiffOn ℝ ∞ ψ {q | q.2 ≠ 0} ∧
    (∀ q, ∀ r : ℝ, 0 < r → ψ (q.1,r • q.2) = ψ q) ∧
    angularLocalization (region L P.Ω Q.Ω) ψ ∧
    ∀ z u, activeMatch P Q z u → ∀ᶠ q in 𝓝 (point L z u), ψ q = 1 := by
  obtain ⟨K,hk,hs,he⟩ := compact_matches P Q L
  have hc := region_cone L P.rep.2.1.1.1 Q.rep.2.1.1.1
  obtain ⟨V,hv,sk,sv,hcV⟩ := exists_open_between_and_isCompact_closure hk hc.1 hs
  obtain ⟨W,hw,sw,sh⟩ := normal_exists_closure_subset hk.isClosed hv sk
  obtain ⟨g,hg,_,eg,og⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv
    isClosed_closure sh
  refine ⟨fun p => (g (unitRay p) : ℂ),fun p hp =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hg.contDiffAt.comp p (raySmooth hp))).contDiffWithinAt,
    fun p r hr => by simp only [ray_scale p hr],⟨closure V,hcV,sv,?_⟩,?_⟩
  · intro p h hp
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
    filter_upwards [(raySmooth hp).continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hn)] with q hq
    have hz : g (unitRay q) = 0 := image_eq_zero_of_notMem_tsupport (by rwa [tsupport,eg])
    simp [hz]
  intro z u h
  have ne : (point L z u).2 ≠ 0 := by
    intro e
    exact (hc.2 _ (hs (he z u h))).1 (by simp [unitRay,e])
  filter_upwards [(raySmooth ne).continuousAt.eventually
    (hw.eventually_mem (sw (he z u h)))] with q hq
  simp [(og _).mp (subset_closure hq)]

section Coeff
variable {a : Leg n n N → ℂ} {m : ℝ} {A : ℕ → Leg n n N → ℂ} {σ : E N → ℂ}

lemma zero_coeff (hσ : SymbolCutoff σ)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (Set.univ ×ˢ {t | t ≠ 0}) ∧
      ∀ z ∈ (Set.univ : Set (E n × E n)), ∀ u : E N, u ≠ 0 → ∀ r : ℝ, 0 < r →
        A j (z,r • u) = (r ^ (m-j) : ℝ) • A j (z,u))
    (rem : ∀ k : ℕ, 0 < k → phaseSymbol Set.univ (m-k)
      (fun q => a q - ∑ j ∈ Finset.range k, σ q.2 * A j q))
    {V} (hv : PhaseCone V) (rapid : ∀ s, phaseBounds (V ∩ {p | 1 ≤ ‖p.2‖}) s a)
    (p) (hp : p ∈ V) (j : ℕ) : A j p = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hn := (hv.2 p hp).1
    have np := norm_pos_iff.mpr hn
    let s := m - ↑(j+1 : ℕ)
    obtain ⟨B,hB,b⟩ := (rem (j+1) (by omega)).2 {p.1} (Set.subset_univ _) isCompact_singleton [] []
    obtain ⟨C,hC,c⟩ := rapid s [] []
    obtain ⟨D,hD,d⟩ := weightBound (isCompact_singleton (x := p))
      (by simpa using hn) s
    obtain ⟨R,hR⟩ := hσ.2.2
    by_contra he
    have na := norm_pos_iff.mpr he
    obtain ⟨r,hr⟩ := exists_gt (max (max (1:ℝ) (max R 1 / ‖p.2‖)) ((C+B)*D / ‖A j p‖))
    simp only [max_lt_iff,div_lt_iff₀ np,div_lt_iff₀ na] at hr
    have rp : 0 < r := zero_lt_one.trans hr.1.1
    let q := (p.1,r • p.2)
    have nq : max R 1 < ‖q.2‖ := by
      simpa [q,norm_smul,abs_of_pos rp] using hr.1.2
    have bc : ‖a q‖ ≤ C * rho q.2 ^ s := by
      have h := c q ⟨(hv.2 p hp).2 r rp,(le_max_right _ _).trans nq.le⟩
      simpa [partials] using h
    have bb : ‖a q - ∑ i ∈ Finset.range (j+1), σ q.2 * A i q‖ ≤ B * rho q.2 ^ s := by
      simpa [partials,s] using b q ⟨rfl,trivial⟩
    have ez : ∑ i ∈ Finset.range j, σ q.2 * A i q = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [q,(hA i).2 p.1 trivial p.2 hn r rp,ih i (Finset.mem_range.mp hi)]
    rw [Finset.sum_range_succ,ez,zero_add,hR _ ((le_max_left _ _).trans_lt nq),one_mul] at bb
    have bound : ‖A j q‖ ≤ (C+B)*D * r ^ s := calc
      _ = ‖a q - (a q - A j q)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add bc bb)
      _ = (C+B) * rho q.2 ^ s := by ring
      _ ≤ (C+B) * (D * r ^ s) := mul_le_mul_of_nonneg_left (d r hr.1.1.le p rfl) (by positivity)
      _ = _ := by ring
    have e : m - (j : ℝ) = s + 1 := by unfold s; push_cast; ring
    change ‖A j (p.1,r • p.2)‖ ≤ _ at bound
    rw [(hA j).2 p.1 trivial p.2 hn r rp,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos rp _),e,Real.rpow_add rp,Real.rpow_one] at bound
    exact (not_lt_of_ge bound) (by
      nlinarith only [mul_lt_mul_of_pos_right hr.2 (Real.rpow_pos_of_pos rp s)])
end Coeff

open private rone peq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

lemma essential_coeff {a : Leg n n N → ℂ} {m : ℝ} {A : ℕ → Leg n n N → ℂ}
    {σ : E N → ℂ} {S : Set (Leg n n N)} (ha : angularLocalization S a)
    (rem : ∀ k : ℕ, 0 < k → phaseSymbol Set.univ (m-k)
      (fun q => a q - ∑ j ∈ Finset.range k, σ q.2 * A j q))
    {V} (hv : PhaseCone V) (zero : ∀ p ∈ V, ∀ j, A j p = 0)
    {p} (hp : p ∈ V) (he : p ∈ phaseEssentialSupport a) : False := by
  obtain ⟨K,hk,_,hs⟩ := ha
  apply he.2
  refine ⟨V,hv,hp,?_⟩
  intro s v w
  obtain ⟨k,hk'⟩ := exists_nat_gt (m-s)
  obtain ⟨C,hC,b⟩ := (rem (k+1) (Nat.succ_pos _)).2 (Prod.fst '' K) (Set.subset_univ _)
    (hk.image continuous_fst) v w
  refine ⟨C,hC,fun q hq => ?_⟩
  have hr := rone q.2
  by_cases ht : q ∈ tsupport a
  · have eq : a =ᶠ[𝓝 q] (fun z => a z - ∑ j ∈ Finset.range (k+1), σ z.2 * A j z) := by
      filter_upwards [hv.1.mem_nhds hq.1] with z hz
      simp [zero z hz]
    rw [(peq eq _).eq_of_nhds]
    apply (b q ⟨⟨_,hs q ht (hv.2 q hq.1).1,rfl⟩,trivial⟩).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow_of_exponent_le hr
    push_cast
    linarith
  rw [partial_zero ht,norm_zero]
  have hpos : 0 < rho q.2 := zero_lt_one.trans_le hr
  positivity

lemma classical_global : classicalPhaseAmplitude Set.univ (phaseOrder (n+n) N P.order) P.a := by
  have e : (rectangle (⊤ : Opens (E n)) (⊤ : Opens (E n)) : Set (E n × E n)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨trivial,trivial⟩
  have h := P.rep.2.2.2.1
  rw [e] at h
  simpa [E] using h

variable {L} {χ : E (N+M+n) → ℂ} {ψ : Point n n N M n → ℂ}

lemma product_angular (hl : angularLocalization (region L P.Ω Q.Ω) ψ) :
    angularLocalization (region L P.Ω Q.Ω) (productAmp P Q L χ ψ) := by
  obtain ⟨K,hk,hs,ha⟩ := hl
  have sub : tsupport (productAmp P Q L χ ψ) ⊆ tsupport ψ := by
    apply closure_mono
    intro q h hz
    exact h (by simp [productAmp,show ψ q = 0 from hz])
  exact ⟨K,hk,hs,fun q h => ha q (sub h)⟩

lemma proper {S : Set (Leg n n N)} {a : Leg n n N → ℂ}
    (ha : angularLocalization S a) (hz : ∀ p, p.2 = 0 → a p = 0) :
    ∃ X Y : Set (E n), IsCompact X ∧ IsCompact Y ∧
      tsupport a ⊆ (X ×ˢ Y) ×ˢ Set.univ := by
  obtain ⟨K,hk,_,hs⟩ := ha
  have hx := hk.image (continuous_fst.fst)
  have hy := hk.image (continuous_fst.snd)
  refine ⟨_,_,hx,hy,closure_minimal ?_ ((hx.isClosed.prod hy.isClosed).prod isClosed_univ)⟩
  intro p hp
  have h := hs p (subset_closure hp) (fun e => hp (hz p e))
  exact ⟨⟨⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩,trivial⟩

lemma projections (H : Matching.Patch L 0 Set.univ Set.univ (region L P.Ω Q.Ω) ψ)
    (hχ : SymbolCutoff χ) (q) (hq : q ∈ region L P.Ω Q.Ω)
    (he : q ∈ phaseEssentialSupport (productAmp P Q L χ ψ)) :
    left L 0 q ∈ phaseEssentialSupport P.a ∧ right L 0 q ∈ phaseEssentialSupport Q.a := by
  obtain ⟨ha,σ,A,hσ,hA,ra⟩ := classical_global P
  obtain ⟨hc,τ,C,hτ,hC,rc⟩ := classical_global Q
  let s := phaseOrder (n+n) N P.order
  let t := phaseOrder (n+n) M Q.order
  let B := coefficient L 0 ψ A C
  have rem : ∀ k : ℕ, 0 < k → phaseSymbol Set.univ (s+t-n-k)
      (fun p => productAmp P Q L χ ψ p - ∑ j ∈ Finset.range k, χ p.2 * B j p) := by
    intro k _
    have e : productAmp P Q L χ ψ = fun p => χ p.2 * term L 0 ψ P.a Q.a p := by
      funext p
      simp only [productAmp,term,mul_assoc]
    rw [e]
    apply (H.estimates (A := A) (C := C) hχ ha hc hσ hτ ra rc k).symbol
    apply (H.cutSmooth hχ ha.1 hc.1).sub
    apply contDiff_iff_contDiffAt.mpr
    intro p
    apply ContDiffAt.sum
    intro j _
    by_cases hp : p.2 = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have ev : ∀ᶠ z in 𝓝 p.2, χ z = 0 := hp.symm ▸ hχ.2.1
      filter_upwards [continuousAt_snd.eventually ev] with z hz
      simp [hz]
    exact (hχ.1.contDiffAt.comp p contDiffAt_snd).mul
      ((H.coefficients hA hC j).1.contDiffAt
        ((isOpen_univ.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
          (show p ∈ Set.univ ×ˢ {t | t ≠ 0} from ⟨trivial,hp⟩)))
  have loc := product_angular P Q (χ := χ) H.loc
  refine ⟨⟨(H.legs q hq).2.2.1,?_⟩,⟨(H.legs q hq).2.2.2,?_⟩⟩
  · rintro ⟨V,hv,hp,rapid⟩
    apply essential_coeff loc rem (region_cone L hv Q.rep.2.1.1.1) _ ⟨hp,hq.2⟩ he
    intro p h j
    apply Finset.sum_eq_zero
    intro i _
    simp [term,zero_coeff hσ hA ra hv rapid _ h.1 i.1]
  · rintro ⟨V,hv,hp,rapid⟩
    apply essential_coeff loc rem (region_cone L P.rep.2.1.1.1 hv) _ ⟨hq.1,hp⟩ he
    intro p h j
    apply Finset.sum_eq_zero
    intro i _
    simp [term,zero_coeff hτ hC rc hv rapid _ h.2 i.2]

open private cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03

theorem exists_data : Expected.exists_data := by
  intro n N M _ _ P Q
  obtain ⟨L,hL⟩ := coordinates N M n
  obtain ⟨ψ,sm,hom,loc,one⟩ := mask P Q L
  obtain ⟨χ,hχ,_⟩ := cutoff (N+M+n)
  have cone := region_cone L P.rep.2.1.1.1 Q.rep.2.1.1.1
  have H : Matching.Patch L 0 Set.univ Set.univ (region L P.Ω Q.Ω) ψ :=
    ⟨isOpen_univ,isOpen_univ,cone,fun q h =>
      ⟨trivial,trivial,(P.rep.2.1.1.1.2 _ h.1).1,(Q.rep.2.1.1.1.2 _ h.2).1⟩,
      loc,sm,fun q _ => hom q⟩
  have ang := product_angular P Q (χ := χ) loc
  refine ⟨⟨L,hL,_,cone,fun _ h => h,ψ,sm,hom,loc,one,χ,hχ,ang,proper ang ?_,
    amplitude L 0 H.ou H.ov cone H.legs (classical_global P) (classical_global Q)
      hχ loc sm H.hom,projections P Q H hχ⟩⟩
  intro p hp
  simp [productAmp,hp,hχ.2.1.self_of_nhds]

end JointExpansions.AN19.GraphMatchData
