import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBorel
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace JointTopology.Differential
namespace Borel
abbrev P := ℝ × ℝ

lemma cutoff {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ (V : Set ℝ) (b : ℝ → ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧ ∀ x ∈ V, b x = 1 := by
  obtain ⟨O, ho, hk, hs, hc⟩ := exists_open_between_and_isCompact_closure hK hU h
  obtain ⟨V, hv, hkv, hvo, -⟩ := exists_open_between_and_isCompact_closure hK ho hk
  obtain ⟨b,hb,-,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_closure hvo
  refine ⟨V,b,hv,hkv,subset_closure.trans (hvo.trans (subset_closure.trans hs)),hb,?_,?_,
    fun x hx => (h1 x).mp (subset_closure hx)⟩
  · simpa only [HasCompactSupport, tsupport, he] using hc
  · simpa only [tsupport, he] using hs

def term (a θ : ℝ → ℝ) (j : ℕ) (e : ℝ) (p : P) :=
  a p.1 / j.factorial * p.2 ^ j * θ (p.2 / e)

lemma regular {a θ : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (ht : ContDiff ℝ ∞ θ) (ct : HasCompactSupport θ) (j : ℕ) {e : ℝ} (he : 0 < e) :
    ContDiff ℝ ∞ (term a θ j e) ∧ HasCompactSupport (term a θ j e) := by
  constructor
  · unfold term
    fun_prop
  · apply HasCompactSupport.intro ((show IsCompact (tsupport a) from ca).prod
      ((show IsCompact (tsupport θ) from ct).image (continuous_id.mul continuous_const :
        Continuous (fun t : ℝ => t * e))))
    intro p hp
    contrapose! hp
    refine ⟨subset_closure (show a p.1 ≠ 0 by intro h; simp [term,h] at hp),
      p.2 / e, subset_closure (show θ (p.2 / e) ≠ 0 by intro h; simp [term,h] at hp),
      div_mul_cancel₀ _ he.ne'⟩

lemma shrink {a θ : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (ht : ContDiff ℝ ∞ θ) (ct : HasCompactSupport θ) (j : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, k < j → ∀ p, ‖iteratedFDeriv ℝ k (term a θ j e) p‖ ≤ (1/2 : ℝ)^j := by
  obtain ⟨hf,hc⟩ := regular ha ca ht ct j zero_lt_one
  obtain ⟨C,hC,bd⟩ := hc.exists_bound_iteratedFDeriv hf j
  let r := max 1 (C / (1/2 : ℝ)^j)
  have hr : 1 ≤ r := le_max_left _ _
  have pos : 0 < r := zero_lt_one.trans_le hr
  have hc' : C ≤ (1/2 : ℝ)^j * r := (div_le_iff₀' (by positivity : 0 < (1/2 : ℝ)^j)).mp (le_max_right _ _)
  let L : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ‖L‖ ≤ r := by
    apply L.opNorm_le_bound pos.le
    intro p
    change ‖(p.1, r * p.2)‖ ≤ _
    rw [Prod.norm_def, Real.norm_eq_abs (r * _), abs_mul, abs_of_pos pos]
    exact max_le ((norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg _) hr))
      (mul_le_mul_of_nonneg_left (norm_snd_le p) pos.le)
  have eq : term a θ j r⁻¹ = (r ^ j)⁻¹ • (term a θ j 1 ∘ L) := by
    ext p
    change _ = (r ^ j)⁻¹ * term a θ j 1 (p.1, r * p.2)
    simp only [term, div_one, div_inv_eq_mul, mul_pow, mul_comm p.2 r]
    field_simp
  refine ⟨_, inv_pos.mpr pos, fun k hk p => ?_⟩
  rw [eq, iteratedFDeriv_const_smul_apply ((hf.comp L.contDiff).of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
    L.iteratedFDeriv_comp_right hf p (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ((1/2 : ℝ)^j * r) * r^k := mul_le_mul ((bd k hk.le _).trans hc')
      (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)
    _ = r^(k+1) * (1/2 : ℝ)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hk) (by positivity)


lemma slice {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => f (s,t)) 0 =
      iteratedFDeriv ℝ k f (s,0) (fun _ => (0,1)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  have h : (fun t => f (s,t)) = (fun z => f ((s,0) + z)) ∘ L := by
    ext t
    simp [L]
  rw [h, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right (show ContDiff ℝ ∞ (fun z => f ((s,0) + z)) by fun_prop) _
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)), iteratedFDeriv_comp_add_left]
  simp [L]

lemma jet {θ : ℝ → ℝ} (hθ : θ =ᶠ[𝓝 0] fun _ => 1) (a : ℝ → ℝ) (j k : ℕ) (e s : ℝ) :
    iteratedDeriv k (fun t => term a θ j e (s,t)) 0 = if k = j then a s else 0 := by
  have h : (fun t => term a θ j e (s,t)) =ᶠ[𝓝 0] fun t => a s / j.factorial * t ^ j := by
    have lim : Tendsto (fun t : ℝ => t / e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const e).tendsto (0 : ℝ)
    filter_upwards [lim.eventually hθ] with t ht
    simp [term,show θ (t/e) = 1 from ht]
  rw [h.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split <;> simp [Nat.factorial_ne_zero]

lemma series {a : ℕ → ℝ → ℝ} {θ : ℝ → ℝ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (ca : ∀ j, HasCompactSupport (a j)) (ht : ContDiff ℝ ∞ θ) (ct : HasCompactSupport θ)
    (hθ : θ =ᶠ[𝓝 0] fun _ => 1) :
    ∃ e : ℕ → ℝ, (∀ j, 0 < e j) ∧
    let f := fun j => term (a j) θ j (e j)
    let F := fun p => ∑' j, f j p
    (∀ j k : ℕ, k < j → ∀ p, ‖iteratedFDeriv ℝ k (f j) p‖ ≤ (1/2 : ℝ)^j) ∧
    (∀ p, Summable fun j => f j p) ∧ ContDiff ℝ ∞ F ∧
    ∀ s k, iteratedDeriv k (fun t => F (s,t)) 0 = a k s := by
  choose e he hb using fun j => shrink (ha j) (ca j) ht ct j
  let f := fun j => term (a j) θ j (e j)
  have hf (j) : ContDiff ℝ ∞ (f j) := (regular (ha j) (ca j) ht ct j (he j)).1
  choose C _ hC using fun k j =>
    (regular (ha j) (ca j) ht ct j (he j)).2.exists_bound_iteratedFDeriv (hf j) k
  let v := fun k j => if k < j then (1/2 : ℝ)^j else C k j
  have hv (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (v k) := by
    refine (summable_congr_atTop ?_).mpr
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [eventually_gt_atTop k] with j hj using ite_eq_left hj
  have bd (k j : ℕ) (p : P) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (f j) p‖ ≤ v k j := by
    unfold v
    split
    · exact hb j k ‹_› p
    · exact hC k j k le_rfl p
  have hF := contDiff_tsum hf hv bd
  refine ⟨e,he,hb,fun p => .of_norm_bounded (hv 0 le_top) (fun j => ?_),hF,fun s k => ?_⟩
  · simpa using bd 0 j p le_top
  rw [slice hF, iteratedFDeriv_tsum_apply hf hv bd le_top]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => P) ℝ (fun _ => (0,1))
  have hs : Summable fun j => iteratedFDeriv ℝ k (f j) (s,0) :=
    .of_norm_bounded (hv k le_top) fun j => bd k j _ le_top
  change A _ = _
  rw [A.map_tsum hs, tsum_eq_single k]
  · exact (slice (hf k) s k).symm.trans ((jet hθ _ _ _ _ _).trans (ite_eq_left rfl))
  · intro j hj
    exact (slice (hf j) s k).symm.trans ((jet hθ _ _ _ _ _).trans (ite_eq_right (Ne.symm hj)))

lemma localized {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U)
    {a : ℕ → ℝ → ℝ} (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) :
    ∃ (V : Set ℝ) (c : ℕ → ℝ → ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      (∀ j, ContDiff ℝ ∞ (c j)) ∧ (∀ j, HasCompactSupport (c j)) ∧ ∀ j, EqOn (a j) (c j) V := by
  obtain ⟨V,b,hv,hkv,hvu,hb,cb,sb,h1⟩ := cutoff hK hU h
  refine ⟨V,fun j => b * a j,hv,hkv,hvu,?_,fun j => cb.mul_right, ?_⟩
  · intro j
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.mul ((ha j).contDiffAt (hU.mem_nhds hx))
    · apply (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@sb x) hx)] with y hy
      simp [show b y = 0 from hy]
  · intro j x hx
    simp [h1 x hx]

lemma theta : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    θ =ᶠ[𝓝 0] fun _ => 1 := by
  obtain ⟨V,b,hv,hkv,-,hb,cb,-,h1⟩ := cutoff (isCompact_singleton (x := (0:ℝ))) isOpen_univ (subset_univ _)
  exact ⟨b,hb,cb, Filter.mem_of_superset (hv.mem_nhds (hkv rfl)) (fun x hx => h1 x hx)⟩
end Borel
open Borel

theorem parametricBorel : Contracts.parametricBorelType := by
  intro K U hK hU h a ha
  obtain ⟨V,c,hv,hkv,hvu,hc,cc,eq⟩ := localized hK hU h ha
  obtain ⟨θ,ht,ct,hθ⟩ := theta
  obtain ⟨e,he,bd,sm,reg,jets⟩ := series hc cc ht ct hθ
  have same (p : P) (hp : p.1 ∈ V) :
      (fun j => term (a j) θ j (e j) p) = fun j => term (c j) θ j (e j) p := by
    ext j
    simp only [term,eq j hp]
  refine ⟨V,θ,e,hv,hkv,hvu,ht,ct,hθ,he,?_,?_,?_,?_⟩
  · intro j hj k hk p hp
    have hh : term (a j) θ j (e j) =ᶠ[𝓝 p] term (c j) θ j (e j) := by
      filter_upwards [continuous_fst.continuousAt (hv.mem_nhds hp)] with q hq using congrFun (same q hq) j
    exact (hh.iteratedFDeriv ℝ k).eq_of_nhds.symm ▸ bd j k (by omega) p
  · intro p hp
    exact (same p hp).symm ▸ sm p
  · exact reg.contDiffOn.congr fun p hp => congrArg tsum (same p hp.1)
  · intro s hs j
    have hh : (fun t => ∑' i, term (a i) θ i (e i) (s,t)) =
        fun t => ∑' i, term (c i) θ i (e i) (s,t) :=
      funext fun t => congrArg tsum (same (s,t) hs)
    exact (congrArg (fun f => iteratedDeriv j f 0) hh).trans ((jets s j).trans (eq j hs).symm)

namespace Borel
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set P} {f : P → F}

def N (S : Set P) (f : P → F) (x : P) := fderivWithin ℝ f S x (0,1)

lemma dSmooth (hs : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ f S) S :=
  hf.fderivWithin hs (by simp)

lemma normalSmooth (hs : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (N S f) S :=
  (dSmooth hs hf).clm_apply contDiffOn_const

lemma jetSmooth (hs : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (j : ℕ) :
    ContDiffOn ℝ ∞ ((N S)^[j] f) S := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [iterate_succ_apply']; exact normalSmooth hs ih

lemma commute (hs : UniqueDiffOn ℝ S) (hd : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ ∞ f S) :
    EqOn (N S (fderivWithin ℝ f S)) (fderivWithin ℝ (N S f) S) S := by
  intro x hx
  have symm := (hf x hx).isSymmSndFDerivWithinAt (by simp) hs (hd hx) hx
  have h := ((dSmooth hs hf).differentiableOn (by simp) x hx).hasFDerivWithinAt
  have he := (h.clm_apply (hasFDerivWithinAt_const (0,1) x S)).fderivWithin (hs x hx)
  unfold N
  rw [he]
  apply ContinuousLinearMap.ext; intro w
  simpa using symm (0,1) w

lemma jetCommute (hs : UniqueDiffOn ℝ S) (hd : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ ∞ f S) (j : ℕ) :
    EqOn ((N S)^[j] (fderivWithin ℝ f S)) (fderivWithin ℝ ((N S)^[j] f) S) S := by
  induction j with
  | zero => intro x hx; rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    intro x hx
    refine Eq.trans ?_ (commute hs hd (jetSmooth hs hf j) hx)
    exact congrArg (fun L : P →L[ℝ] (P →L[ℝ] F) => L (0,1)) (fderivWithin_congr ih (ih hx))

def right (W : Set P) := W ∩ {p | 0 ≤ p.2}

variable {W V : Set P}

lemma unique (hw : IsOpen W) : UniqueDiffOn ℝ (right W) := by
  unfold right
  rw [inter_comm]
  convert (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Ici (0:ℝ))).inter hw using 1
  ext; simp

lemma dense (hw : IsOpen W) : right W ⊆ closure (interior (right W)) := by
  have eq : right W = W ∩ ((univ : Set ℝ) ×ˢ Ici (0:ℝ)) := by ext; simp [right]
  rw [eq, interior_inter, hw.interior_eq, interior_prod_eq, interior_univ, interior_Ici]
  apply Subset.trans _ hw.inter_closure
  simp [closure_prod_eq]

def Flat (S V : Set P) (f : P → F) : Prop :=
  ∀ j : ℕ, ∀ s : ℝ, (s,0) ∈ V → (N S)^[j] f (s,0) = 0

lemma flatDeriv (hw : IsOpen W) (hv : IsOpen V) (hvw : V ⊆ W)
    (hf : ContDiffOn ℝ ∞ f (right W)) (h : Flat (right W) V f) :
    Flat (right W) V (fderivWithin ℝ f (right W)) := by
  intro j s hs
  have hx : (s,0) ∈ right W := ⟨hvw hs,show (0:ℝ) ≤ 0 from le_rfl⟩
  rw [jetCommute (unique hw) (dense hw) hf j hx]
  let D := fderivWithin ℝ ((N (right W))^[j] f) (right W) (s,0)
  have vert : D (0,1) = 0 := by
    have q := h (j+1) s hs
    rw [iterate_succ_apply'] at q
    exact q
  have hd := ((jetSmooth (unique hw) hf j).differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have line : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) (1,0) s :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasDerivAt
  have ev : ∀ᶠ t in 𝓝 s, (t,(0:ℝ)) ∈ V := line.continuousAt (hv.mem_nhds hs)
  have hz : HasDerivAt (fun _ : ℝ => (0:F)) (D (1,0)) s :=
    (hd.comp_hasDerivAt (f := fun t : ℝ => (t,(0:ℝ))) s line (ev.mono fun t ht => ⟨hvw ht,show (0:ℝ) ≤ 0 from le_rfl⟩)).congr_of_eventuallyEq
      (ev.mono fun t ht => (h j t ht).symm)
  have hor := hz.unique (hasDerivAt_const s 0)
  change D = 0
  apply ContinuousLinearMap.ext; intro p
  rw [show p = p.1 • ((1,0):P) + p.2 • ((0,1):P) by ext <;> simp]
  simp only [map_add,map_smul,hor,vert,smul_zero,add_zero,zero_apply]


def extend (f : P → F) (p : P) : F := if 0 ≤ p.2 then f p else 0

lemma extendDeriv (hw : IsOpen W) (hv : IsOpen V) (hvw : V ⊆ W)
    (hf : ContDiffOn ℝ ∞ f (right W)) (h : Flat (right W) V f) (x : P) (hx : x ∈ V) :
    HasFDerivAt (extend f) (extend (fderivWithin ℝ f (right W)) x) x := by
  have hr (he : 0 ≤ x.2) : HasFDerivWithinAt (extend f)
      (extend (fderivWithin ℝ f (right W)) x) (right W) x := by
    rw [show extend (fderivWithin ℝ f (right W)) x = _ from
      ite_eq_left (t := fderivWithin ℝ f (right W) x) (e := 0) he]
    exact ((hf.differentiableOn (by simp) x ⟨hvw hx,he⟩).hasFDerivWithinAt).congr
      (fun p hp => ite_eq_left (show 0 ≤ p.2 from hp.2)) (ite_eq_left he)
  rcases lt_trichotomy x.2 0 with hn | hz | hp
  · have he : extend f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt (gt_mem_nhds hn)] with p hq
      exact ite_eq_right (not_le.mpr hq)
    simp only [extend,ite_eq_right (not_le.mpr hn)]
    exact (hasFDerivAt_const (0:F) x).congr_of_eventuallyEq he
  · have ex : (x.1,(0:ℝ)) = x := by rw [← hz]
    have eq : extend f x = 0 := by
      simpa [extend,hz,ex] using (show f x = 0 by
        exact ex ▸ (show f (x.1,0) = 0 from h 0 x.1 (ex.symm ▸ hx)))
    have ed : extend (fderivWithin ℝ f (right W)) x = 0 := by
      simp only [extend,hz,le_refl,↓reduceIte]
      have q := flatDeriv hw hv hvw hf h 0 x.1 (by rwa [ex])
      rw [iterate_zero_apply,ex] at q
      exact q
    have hl : HasFDerivWithinAt (extend f) (extend (fderivWithin ℝ f (right W)) x)
        {p | p.2 < 0} x := by
      rw [ed]
      exact (hasFDerivWithinAt_const (0:F) x _).congr
        (fun p hp => ite_eq_right (not_le.mpr hp)) eq
    apply ((hr hz.ge).union hl).hasFDerivAt
    exact mem_of_superset (hw.mem_nhds (hvw hx)) fun p hp =>
      (le_or_gt 0 p.2).imp (fun q => ⟨hp,q⟩) id
  · exact (hr hp.le).hasFDerivAt (inter_mem (hw.mem_nhds (hvw hx))
      (continuous_snd.continuousAt (Ici_mem_nhds hp)))


lemma extendSmooth (hw : IsOpen W) (hv : IsOpen V) (hvw : V ⊆ W)
    (hf : ContDiffOn ℝ ∞ f (right W)) (h : Flat (right W) V f) :
    ContDiffOn ℝ ∞ (extend f) V := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (extendDeriv hw hv hvw hf h x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hv]
    exact ⟨fun x hx => (extendDeriv hw hv hvw hf h x hx).differentiableAt.differentiableWithinAt,
      by simp, (ih (dSmooth (unique hw) hf) (flatDeriv hw hv hvw hf h)).congr
        (fun x hx => (extendDeriv hw hv hvw hf h x hx).fderiv)⟩

lemma jetSub {g : P → F} (hs : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) (j : ℕ) :
    EqOn ((N S)^[j] (f - g)) ((N S)^[j] f - (N S)^[j] g) S := by
  induction j with
  | zero => intro x hx; rfl
  | succ j ih =>
    intro x hx
    simp only [iterate_succ_apply',Pi.sub_apply]
    change fderivWithin ℝ ((N S)^[j] (f - g)) S x (0,1) = _
    rw [fderivWithin_congr ih (ih hx), fderivWithin_sub (hs x hx)
      ((jetSmooth hs hf j).differentiableOn (by simp) x hx)
      ((jetSmooth hs hg j).differentiableOn (by simp) x hx)]
    rfl

lemma jetGlobal (hs : UniqueDiffOn ℝ S) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    EqOn ((N S)^[j] f) (fun p => iteratedDeriv j (fun t => f (p.1,t)) p.2) S := by
  induction j generalizing f with
  | zero => intro x hx; simp
  | succ j ih =>
    let g := fun p => fderiv ℝ f p (0,1)
    have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have eq : EqOn (N S f) g S := by
      intro x hx
      unfold N g
      rw [fderivWithin_eq_fderiv (hs x hx) (hf.differentiable (by simp) x)]
    have eq' (k : ℕ) : EqOn ((N S)^[k] (N S f)) ((N S)^[k] g) S := by
      induction k with
      | zero => exact eq
      | succ k hk =>
        rw [iterate_succ_apply',iterate_succ_apply']
        intro x hx
        exact congrArg (fun L : P →L[ℝ] F => L (0,1)) (fderivWithin_congr hk (hk hx))
    intro x hx
    have line (t : ℝ) : HasDerivAt (fun u : ℝ => (x.1,u)) (0,1) t := by
      simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt (x := t)).hasDerivAt.const_add
        ((x.1,0) : P)
    have de : deriv (fun u => f (x.1,u)) = fun u => g (x.1,u) := by
      ext t
      exact (((hf.differentiable (by simp) (x.1,t)).hasFDerivAt).comp_hasDerivAt t
        (line t)).deriv
    rw [iterate_succ_apply, eq' j hx, ih hg hx]
    simp only [iteratedDeriv_succ', de]

end Borel

theorem oneSidedExtension : Contracts.oneSidedExtensionType := by
  intro K W hK hw h f hf
  let U := {s : ℝ | (s,(0:ℝ)) ∈ W}
  have hu : IsOpen U := hw.preimage (continuous_id.prodMk continuous_const)
  have hku : K ⊆ U := fun s hs => h ⟨hs,rfl⟩
  let a := fun (j : ℕ) (s : ℝ) => (N (right W))^[j] f (s,0)
  have ha (j) : ContDiffOn ℝ ∞ (a j) U := by
    exact (jetSmooth (unique hw) hf j).comp
      (show ContDiffOn ℝ ∞ (fun s : ℝ => (s,(0:ℝ))) U by fun_prop)
      (fun s hs => ⟨hs,show (0:ℝ) ≤ 0 from le_rfl⟩)
  obtain ⟨O,c,ho,hko,-,hc,cc,eq⟩ := localized hK hu hku ha
  obtain ⟨θ,ht,ct,hθ⟩ := theta
  obtain ⟨e,-,-,-,reg,jets⟩ := series hc cc ht ct hθ
  let g := fun p => ∑' j, term (c j) θ j (e j) p
  have hg : ContDiff ℝ ∞ g := reg
  let V := W ∩ Prod.fst ⁻¹' O
  have hv : IsOpen V := hw.inter (ho.preimage continuous_fst)
  have flat : Flat (right W) V (f - g) := by
    intro j s hs
    have hx : (s,0) ∈ right W := ⟨hs.1,show (0:ℝ) ≤ 0 from le_rfl⟩
    rw [jetSub (unique hw) hf hg.contDiffOn j hx, Pi.sub_apply,
      jetGlobal (unique hw) hg j hx, sub_eq_zero]
    exact (eq j hs.2).trans (jets s j).symm
  refine ⟨V,Borel.extend (f - g) + g,hv,fun p hp => ⟨h hp,hko hp.1⟩,inter_subset_left,
    (extendSmooth hw hv inter_subset_left (hf.sub hg.contDiffOn) flat).add hg.contDiffOn,?_⟩
  intro p hp
  simp [Borel.extend,show 0 ≤ p.2 from hp.2]

end JointTopology.Differential


