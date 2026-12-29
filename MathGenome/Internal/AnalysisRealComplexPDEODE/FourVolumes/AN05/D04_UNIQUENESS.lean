import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_UNIQUENESS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_COMPARISON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_EXAMPLE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_PRODUCTS

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped Topology ENNReal
namespace FourVolumes.AN05.D04_UNIQUENESS
open BedfordTaylor BedfordTaylor.MaxLocal D04_EXAMPLE D04_COMPARISON Recursive CoefficientMass
open Regularization Radial
open private combo from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MONOTONE
variable {n : ℕ} {Ω : Opens (Cn n)} {u v : Cn n → ℝ} {μ ν : Measure (Cn n)}

def Mixed (Ω : Opens (Cn n)) (xs : List (Cn n → ℝ)) (μ : Measure (Cn n)) :=
  ∃ S, RecursiveProduct (unitCurrent Ω) xs S ∧ IsTraceMeasure n S μ

lemma existsMixed (hn : 1 ≤ n) (xs : List (Cn n → ℝ)) (hl : xs.length = n)
    (hx : ∀ f ∈ xs, BoundedPSH Ω f) : ∃ μ, Mixed Ω xs μ := by
  have h := recursiveExists hn (unitPositive Ω) (unitClosed Ω) xs (by simp [hl]) hx
  obtain ⟨S,hS,-⟩ := h.1
  have hp := (h.2 S hS).1
  rw [hl,zero_add] at hp
  obtain ⟨μ,hm⟩ := D04.products.2.2.2.2.1 hn hp
  exact ⟨μ,S,hS,hm⟩

lemma traceAdd {S R : Current Ω} {τ : Measure (Cn n)}
    (hs : IsTraceMeasure n S μ) (hr : IsTraceMeasure n R ν)
    (ht : IsTraceMeasure n (S + R) τ) : τ = μ + ν := by
  have fin : FiniteInside Ω (μ + ν) := fun K hk h =>
    ENNReal.add_lt_top.mpr ⟨(hs.1.2 K hk h).1,(hr.1.2 K hk h).1⟩
  suffices e : τ.restrict Ω = (μ + ν).restrict Ω by
    rwa [ht.1.1,Measure.restrict_add,hs.1.1,hr.1.1] at e
  apply smoothExt (fun K hk h => (ht.1.2 K hk h).1) fin
  intro χ
  rw [integral_add_measure (testInt hs.1 χ) (testInt hr.1 χ)]
  have e : traceAction n (S+R) (liftReal χ) =
      traceAction n S (liftReal χ) + traceAction n R (liftReal χ) := rfl
  rw [ht.2,hs.2,hr.2] at e
  change (∫ z, (χ z : ℂ) ∂τ) = (∫ z, (χ z : ℂ) ∂μ) + ∫ z, (χ z : ℂ) ∂ν at e
  simp only [integral_complex_ofReal,← Complex.ofReal_add,Complex.ofReal_inj] at e
  exact e

lemma splitMixed (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (xs ys : List (Cn n → ℝ)) (hl : xs.length + 1 + ys.length = n)
    (h : ∀ f ∈ xs ++ ys, BoundedPSH Ω f) {τ : Measure (Cn n)}
    (hm : Mixed Ω (xs ++ u :: ys) μ) (hr : Mixed Ω (xs ++ v :: ys) ν)
    (ht : Mixed Ω (xs ++ (fun z => u z + v z) :: ys) τ) : τ = μ + ν := by
  obtain ⟨S,hS,tS⟩ := hm
  obtain ⟨R,hR,tR⟩ := hr
  obtain ⟨Q,hQ,tQ⟩ := ht
  have lin := (productLinear hn (unitPositive Ω) (unitClosed Ω) xs ys u v 1 1
    (by omega) h hu hv zero_le_one zero_le_one).2
  simp only [one_mul,one_smul] at lin
  rw [(lin S R Q hS hR hQ).1] at tQ
  exact traceAdd tS tR tQ

lemma expand (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (k : ℕ) (xs : List (Cn n → ℝ)) (hl : xs.length + 1 + k = n)
    (hx : ∀ f ∈ xs, BoundedPSH Ω f) {τ : Measure (Cn n)}
    (hm : Mixed Ω (xs ++ List.replicate (k+1) u) μ)
    (hr : Mixed Ω (xs ++ List.replicate (k+1) v) ν)
    (ht : Mixed Ω (xs ++ List.replicate (k+1) (fun z => u z + v z)) τ)
    (E : Set (Cn n)) : μ E + ν E ≤ τ E := by
  let g := fun z => u z + v z
  have hg : BoundedPSH Ω g := by
    simpa only [one_mul] using combo hu hv zero_le_one zero_le_one
  induction k generalizing xs μ ν τ with
  | zero =>
    rw [splitMixed hn hu hv xs [] hl (by simpa using hx) hm hr ht,Measure.add_apply]
  | succ k ih =>
    have ex (a b : Cn n → ℝ) (ha : BoundedPSH Ω a) (hb : BoundedPSH Ω b) :
        ∃ ρ, Mixed Ω ((xs ++ [a]) ++ List.replicate (k+1) b) ρ := by
      apply existsMixed hn _ (by simp; omega)
      intro f hf
      simp only [List.mem_append,List.mem_singleton,List.mem_replicate] at hf
      rcases hf with (h|rfl)|⟨_,rfl⟩
      · exact hx f h
      · exact ha
      · exact hb
    obtain ⟨α,hα⟩ := ex u g hu hg
    obtain ⟨β,hβ⟩ := ex v g hv hg
    obtain ⟨γ,hγ⟩ := ex u v hu hv
    obtain ⟨δ,hδ⟩ := ex v u hv hu
    have he := splitMixed hn hu hv xs (List.replicate (k+1) g)
      (by simp; omega) (by
        intro f hf
        rcases List.mem_append.mp hf with h|h
        · exact hx f h
        obtain rfl := (List.mem_replicate.mp h).2
        exact hg) (μ := α) (ν := β) (τ := τ)
      (by simpa using hα) (by simpa using hβ) (by rw [List.replicate_succ] at ht; exact ht)
    have aux (a : Cn n → ℝ) (ha : BoundedPSH Ω a) :
        ∀ f ∈ xs ++ [a], BoundedPSH Ω f := by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact hx f h
      rwa [List.mem_singleton.mp h]
    have l := ih (xs ++ [u]) (by simp; omega) (aux u hu) (μ := μ)
      (by rw [List.replicate_succ] at hm; simpa using hm) hγ hα
    have r := ih (xs ++ [v]) (by simp; omega) (aux v hv) hδ (ν := ν)
      (by rw [List.replicate_succ] at hr; simpa using hr) hβ
    rw [he,Measure.add_apply]
    exact add_le_add (le_trans le_self_add l) (le_trans le_add_self r)

lemma recoverOrder (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (hz : lebesgueVolume n {y | y ∈ Ω ∧ u y < v y} = 0)
    (x : Cn n) (hx : x ∈ Ω) : v x ≤ u x := by
  obtain ⟨ρ,hρ⟩ := radialKernel n
  have lim (w : Cn n → ℝ) (hw : BoundedPSH Ω w) :
      Tendsto (fun ε => conv (fun z => ↑(w z)) ρ ε x) (𝓝[>] 0) (𝓝 (w x)) := by
    have h := ((regularization hw.1 (fun y hy =>
      ⟨y,mem_connectedComponentIn hy,EReal.coe_ne_bot _⟩)).2 hρ).2.1 x hx
    exact (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp h.2
      |>.congr' (Eventually.of_forall fun ε => by simp [conv])
  have he : ∀ᵐ y ∂lebesgueVolume n, ¬ (y ∈ Ω ∧ u y < v y) := by
    rw [ae_iff]
    simpa using hz
  apply le_trans (le_max_right (u x) (v x))
  apply le_of_tendsto_of_tendsto (lim _ (maxBound hu hv)) (lim _ hu)
  filter_upwards [self_mem_nhdsWithin,small Ω.isOpen (isCompact_singleton (x := x))
    (Set.singleton_subset_iff.mpr hx)] with ε (hε : 0 < ε) hs
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases h : ρ (ε⁻¹ • (x-y)) = 0
  · simp [rescaledMollifier,h]
  have b := hρ.2.2.2.1 (show ε⁻¹ • (x-y) ∈ Function.support ρ from h)
  simp only [euclideanBall,Set.mem_ofPred_eq,euclideanDist,sub_zero,len_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε),inv_mul_lt_iff₀ hε,mul_one] at b
  have hy' : y ∈ Ω := by
    apply region_ball (hs (Set.mem_singleton x))
    change euclideanLength (y-x) ≤ ε
    simpa [euclideanLength,norm_sub_rev (x _) (y _)] using b.le
  simp [max_eq_left (le_of_not_gt (fun h => hy ⟨hy',h⟩) : v y ≤ u y)]

lemma superadd (hu : IsMongeAmpere Ω u μ) (hv : IsMongeAmpere Ω v ν) :
    ∃ τ, IsMongeAmpere Ω (fun z => u z + v z) τ ∧
      ∀ E : Set (Cn n), μ E + ν E ≤ τ E := by
  have hn := hu.1
  let g := fun z => u z + v z
  have hg : BoundedPSH Ω g := by
    simpa only [one_mul] using combo hu.2.1 hv.2.1 zero_le_one zero_le_one
  obtain ⟨τ,ht⟩ := existsMixed hn (List.replicate n g) (by simp) (Ω := Ω) (by
    intro f hf
    rw [(List.mem_replicate.mp hf).2]
    exact hg)
  refine ⟨τ,⟨hn,hg,ht⟩,fun E => ?_⟩
  have e : n - 1 + 1 = n := by omega
  apply expand hn hu.2.1 hv.2.1 (n-1) [] (by simp; omega) (by simp)
  · rw [e]; exact hu.2.2
  · rw [e]; exact hv.2.2
  · rw [e]; exact ht


theorem domination : Expected.domination := by
  intro n Ω u v μ ν ho hu hv bu bv bd hle x hx
  by_contra! h
  obtain ⟨C,hC⟩ := ho.isCompact_closure.exists_bound_of_continuousOn
    ((len_cont (n := n)).pow 2).continuousOn
  have upper (y : Cn n) (hy : y ∈ Ω) : euclideanLength y ^ 2 ≤ C :=
    (Real.le_norm_self _).trans (hC y (subset_closure hy))
  have hc := (sq_nonneg _).trans (upper x hx)
  let a := (v x - u x) / (C + 2)
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by linarith)
  have eq : a * (C + 2) = v x - u x := div_mul_cancel₀ _ (by linarith)
  let b := -(a * (C + 1))
  let w := fun y => v y + radial a b y
  have gap (y : Cn n) (hy : y ∈ Ω) : w y ≤ v y - a := by
    unfold w radial b
    linarith [mul_le_mul_of_nonneg_left (upper y hy) ha.le]
  have hxw : u x < w x := by
    unfold w radial b
    linarith [mul_nonneg ha.le (sq_nonneg (euclideanLength x))]
  have hb := (radialNormalization hu.1 Ω a b ha.le).2
  obtain ⟨τ,ht,hl⟩ := superadd hv hb
  have bw : ∃ M : ℝ, ∀ y ∈ Ω, |w y| ≤ M := by
    obtain ⟨M,hM⟩ := bv
    obtain ⟨L,hL⟩ := ho.isCompact_closure.exists_bound_of_continuousOn
      (radialSmooth (n := n) a b).continuous.continuousOn
    refine ⟨M + L,fun y hy => (abs_add_le _ _).trans (add_le_add (hM y hy) ?_)⟩
    simpa only [Real.norm_eq_abs] using hL y (subset_closure hy)
  let E := {y | y ∈ Ω ∧ u y < w y}
  have sub : E ⊆ (Ω : Set (Cn n)) := fun _ hy => hy.1
  have hs : closure E ⊆ Ω := by
    intro z hz
    by_contra he
    have hf : z ∈ frontier (Ω : Set (Cn n)) :=
      ⟨closure_mono sub hz,fun hi => he (interior_subset hi)⟩
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      (eventually_nhdsWithin_iff.mp (bd z hf a ha))).exists
    exact (hy' hy.1).not_ge (hy.2.le.trans (gap y hy.1))
  have fin : ν E < ∞ := (measure_mono subset_closure).trans_lt
    (((radon hv).2 _ (ho.subset sub).isCompact_closure hs).1)
  have cmp : τ E ≤ μ E := boundedComparison ho hu ht bu bw (by
    intro z hz ε hε
    filter_upwards [bd z hz a ha,self_mem_nhdsWithin] with y hy hy'
    exact ((sub_lt_self (w y) hε).trans_le (gap y hy')).trans hy)
  have l := (hl E).trans (cmp.trans (hle E))
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' Ω.isOpen.measurableSet,
    Set.inter_eq_self_of_subset_left sub] at l
  have zero := (ENNReal.add_le_add_iff_left fin.ne).mp (l.trans_eq (add_zero (ν E)).symm)
  have hz : lebesgueVolume n E = 0 :=
    (mul_eq_zero.mp (nonpos_iff_eq_zero.mp zero)).resolve_left (by positivity)
  exact hxw.not_ge (recoverOrder hu.2.1 ht.2.1 hz x hx)

theorem uniqueness : Expected.uniqueness := by
  intro n Ω u v μ ν ho hu hv bu bv bd e x hx
  apply le_antisymm
  · apply domination ho hv hu bv bu _ e.ge x hx
    intro z hz ε hε
    filter_upwards [(bd z hz).eventually (gt_mem_nhds hε)] with y hy
    change u y - v y < ε at hy
    linarith
  · apply domination ho hu hv bu bv _ e.le x hx
    intro z hz ε hε
    filter_upwards [(bd z hz).eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with y hy
    change -ε < u y - v y at hy
    linarith

end FourVolumes.AN05.D04_UNIQUENESS
