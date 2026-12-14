import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DifferentiatedEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SobolevDerivatives
import MathGenome.Internal.LinearPDE.P201.Common.Cutoff

noncomputable section
namespace Geo0701.DifferentiatedEquation
open Set MeasureTheory Filter
open P201Specs P201Specs.InteriorH2
open P102.U4 (coefficientPartial derivative_add derivative_zero distributionPartial_add
  distributionPartial_singleton_apply regular_pairing regular_injectivity
  testPartialWord testPartialWord_coe domainLp_locallyIntegrable)
open P102.U4.DifferenceQuotient
open Geo0701.SobolevDerivatives.Spec (RepresentsDerivative)
open Spec (coefficientEntry productExpansion commutatorExpansion load)
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ} {Ω V : Domain n}

private abbrev D (β : MultiIndex n) (T : Distribution ℝ V) := distributionDerivative β T

private def derivativeMap (β : MultiIndex n) :
    Distribution ℝ V →ₗ[ℝ] Distribution ℝ V where
  toFun := D β
  map_add' := distributionPartial_add β
  map_smul' := by
    intro c T
    ext φ
    simp [P102.U4.distributionPartial, mul_left_comm]

private theorem D_sum {ι : Type*} (s : Finset ι) (F : ι → Distribution ℝ V)
    (β : MultiIndex n) : D β (∑ i ∈ s, F i) = ∑ i ∈ s, D β (F i) :=
  map_sum (derivativeMap β) F s

private theorem D_zero (β : MultiIndex n) : D β (0 : Distribution ℝ V) = 0 :=
  map_zero (derivativeMap β)

private theorem D_comm (α β : MultiIndex n) (T : Distribution ℝ V) :
    D α (D β T) = D β (D α T) := by
  change P102.U4.distributionPartial α (P102.U4.distributionPartial β T) = _
  rw [← derivative_add n ℝ V, add_comm, derivative_add n ℝ V]

private theorem subdomain (h : InteriorH2.RelativelyCompactIn V Ω) : V ≤ Ω :=
  subset_closure.trans h.2

private def restrictCoeff (h : V ≤ Ω) (a : SmoothCoefficient ℝ Ω) : SmoothCoefficient ℝ V :=
  ⟨a.val, a.property.mono h⟩

private abbrev mulDist (h : V ≤ Ω) (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ V) :=
  distributionMultiply (restrictCoeff h a) T

private theorem mulDist_deriv (h : V ≤ Ω) (a : SmoothCoefficient ℝ Ω)
    (T : Distribution ℝ V) (i : Fin n) :
    D {i} (mulDist h a T) =
      mulDist h (coefficientPartial i a) T + mulDist h a (D {i} T) := by
  exact (P201.cutoffFirstDerivative n ℝ V (restrictCoeff h a) T i).trans (add_comm _ _)

private theorem memLp_locallyIntegrable {f : Space n → ℝ}
    (hf : MemLp f 2 (domainMeasure V)) : LocallyIntegrableOn f V volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))

private theorem coefficient_mul_memLp (h : InteriorH2.RelativelyCompactIn V Ω)
    (a : SmoothCoefficient ℝ Ω) {f : Space n → ℝ} (hf : MemLp f 2 (domainMeasure V)) :
    MemLp (fun x => a.val x * f x) 2 (domainMeasure V) := by
  have hc := a.property.continuousOn.mono h.2
  obtain ⟨C, hC⟩ := h.1.exists_bound_of_continuousOn hc
  have ha : AEStronglyMeasurable a.val (domainMeasure V) := (hc.mono subset_closure).aestronglyMeasurable V.isOpen.measurableSet
  apply hf.of_le_mul (c := C) (ha.mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
  change ‖a.val x * f x‖ ≤ C * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)

private theorem regular_mul (h : V ≤ Ω) (a : SmoothCoefficient ℝ Ω)
    {f : Space n → ℝ} (hf : LocallyIntegrableOn f V volume)
    (haf : LocallyIntegrableOn (fun x => a.val x * f x) V volume) :
    regularDistribution V (fun x => a.val x * f x) = mulDist h a (regularDistribution V f) := by
  ext φ
  change regularDistribution V _ φ =
    P102.U4.distributionMultiplier (restrictCoeff h a) (regularDistribution V f) φ
  rw [P102.U4.distributionMultiplier_apply, regular_pairing n ℝ V _ haf,
    regular_pairing n ℝ V _ hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (a.val x * f x) * φ x = f x * (a.val x * φ x)
    ring

private theorem regular_add {f g : Space n → ℝ}
    (hf : LocallyIntegrableOn f V volume) (hg : LocallyIntegrableOn g V volume) :
    regularDistribution V (f + g) = regularDistribution V f + regularDistribution V g := by
  ext φ
  simp only [add_apply, regular_pairing n ℝ V _ (hf.add hg),
    regular_pairing n ℝ V _ hf, regular_pairing n ℝ V _ hg, Pi.add_apply, add_mul]
  exact integral_add
    (by simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      (φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hf).restrict)
    (by simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      (φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hg).restrict)

private theorem regular_zero : regularDistribution V (0 : Space n → ℝ) = 0 := by
  ext φ
  change regularDistribution V (fun _ => 0) φ = (0 : Distribution ℝ V) φ
  rw [regular_pairing n ℝ V _ locallyIntegrableOn_zero]
  simp

private def RepresentsLp (V : Domain n) (f : Space n → ℝ) (T : Distribution ℝ V) : Prop :=
  MemLp f 2 (domainMeasure V) ∧ regularDistribution V f = T

private theorem RepresentsLp.add {f g : Space n → ℝ} {S T : Distribution ℝ V}
    (hf : RepresentsLp V f S) (hg : RepresentsLp V g T) :
    RepresentsLp V (f + g) (S + T) :=
  ⟨hf.1.add hg.1, by rw [regular_add (memLp_locallyIntegrable hf.1)
    (memLp_locallyIntegrable hg.1), hf.2, hg.2]⟩

private theorem RepresentsLp.zero : RepresentsLp V 0 0 :=
  ⟨MemLp.zero, regular_zero⟩

private theorem RepresentsLp.sum {ι : Type*} (s : Finset ι) {f : ι → Space n → ℝ}
    {T : ι → Distribution ℝ V} (h : ∀ i ∈ s, RepresentsLp V (f i) (T i)) :
    RepresentsLp V (∑ i ∈ s, f i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RepresentsLp.zero (V := V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem RepresentsLp.mul (h : InteriorH2.RelativelyCompactIn V Ω)
    (a : SmoothCoefficient ℝ Ω) {f : Space n → ℝ} {T : Distribution ℝ V}
    (hf : RepresentsLp V f T) :
    RepresentsLp V (fun x => a.val x * f x) (mulDist (subdomain h) a T) := by
  have hm := coefficient_mul_memLp h a hf.1
  exact ⟨hm, (regular_mul _ a (memLp_locallyIntegrable hf.1)
    (memLp_locallyIntegrable hm)).trans (congrArg _ hf.2)⟩

private theorem productExpansion_rel {R S : Type*} [Add R] [Add S]
    (P : R → S → Prop)
    (hadd : ∀ {r r' s s'}, P r s → P r' s' → P (r + r') (s + s'))
    (f : SmoothCoefficient ℝ Ω → MultiIndex n → R)
    (g : SmoothCoefficient ℝ Ω → MultiIndex n → S)
    (m : ℕ) (h : ∀ a β, β.card ≤ m → P (f a β) (g a β))
    (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n)
    (hb : l.length + β.card ≤ m) :
    P (productExpansion f l a β) (productExpansion g l a β) := by
  induction l generalizing a β with
  | nil => exact h a β (by simpa using hb)
  | cons i l ih =>
    apply hadd
    · exact ih _ β (by simp only [List.length_cons] at hb; omega)
    · exact ih a ({i} + β) (by
        simp only [List.length_cons, Multiset.card_add, Multiset.card_singleton] at *; omega)

private theorem commutatorExpansion_rel {R S : Type*} [Add R] [Add S] [Zero R] [Zero S]
    (P : R → S → Prop) (hzero : P 0 0)
    (hadd : ∀ {r r' s s'}, P r s → P r' s' → P (r + r') (s + s'))
    (f : SmoothCoefficient ℝ Ω → MultiIndex n → R)
    (g : SmoothCoefficient ℝ Ω → MultiIndex n → S)
    (m : ℕ) (h : ∀ a β, β.card ≤ m → P (f a β) (g a β))
    (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n)
    (hb : l.length + β.card ≤ m + 1) :
    P (commutatorExpansion f l a β) (commutatorExpansion g l a β) := by
  induction l generalizing a β with
  | nil => exact hzero
  | cons i l ih =>
    apply hadd
    · exact productExpansion_rel P hadd f g m h l _ β (by
        simp only [List.length_cons] at hb; omega)
    · exact ih a ({i} + β) (by
        simp only [List.length_cons, Multiset.card_add, Multiset.card_singleton] at *; omega)

private theorem D_add_index (α β : MultiIndex n) (T : Distribution ℝ V) :
    D (α + β) T = D α (D β T) := derivative_add n ℝ V α β T

private theorem word_cons (i : Fin n) (l : List (Fin n)) :
    ((i :: l : List (Fin n)) : MultiIndex n) = (l : MultiIndex n) + {i} := by
  rw [add_comm, Multiset.singleton_add]
  rfl

private theorem productExpansion_distribution (h : V ≤ Ω) (T : Distribution ℝ V)
    (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n) :
    D (l : MultiIndex n) (mulDist h a (D β T)) =
      productExpansion (fun b γ => mulDist h b (D γ T)) l a β := by
  induction l generalizing a β with
  | nil => exact derivative_zero n ℝ V _
  | cons i l ih =>
    rw [word_cons, D_add_index, mulDist_deriv]
    change P102.U4.distributionPartial _ (_ + _) = _
    rw [distributionPartial_add]
    change D (l : MultiIndex n) (mulDist h (coefficientPartial i a) (D β T)) +
      D (l : MultiIndex n) (mulDist h a (D {i} (D β T))) = _
    rw [← D_add_index, ih, ih, productExpansion]

private theorem productExpansion_split (g : SmoothCoefficient ℝ Ω → MultiIndex n →
    Distribution ℝ V) (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n) :
    productExpansion g l a β =
      g a ((l : MultiIndex n) + β) + commutatorExpansion g l a β := by
  induction l generalizing β with
  | nil => simp [productExpansion, commutatorExpansion]
  | cons i l ih =>
    rw [productExpansion, commutatorExpansion, ih, word_cons, add_assoc]
    abel

private theorem productExpansion_map (F : Distribution ℝ V →ₗ[ℝ] Distribution ℝ V)
    (g : SmoothCoefficient ℝ Ω → MultiIndex n → Distribution ℝ V)
    (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n) :
    F (productExpansion g l a β) =
      productExpansion (fun b γ => F (g b γ)) l a β := by
  induction l generalizing a β with
  | nil => rfl
  | cons i l ih => simp only [productExpansion, map_add, ih]

private theorem commutatorExpansion_map (F : Distribution ℝ V →ₗ[ℝ] Distribution ℝ V)
    (g : SmoothCoefficient ℝ Ω → MultiIndex n → Distribution ℝ V)
    (l : List (Fin n)) (a : SmoothCoefficient ℝ Ω) (β : MultiIndex n) :
    F (commutatorExpansion g l a β) =
      commutatorExpansion (fun b γ => F (g b γ)) l a β := by
  induction l generalizing β with
  | nil => exact map_zero F
  | cons i l ih => simp only [commutatorExpansion, map_add, productExpansion_map, ih]

private def operator {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (h : V ≤ Ω) (T : Distribution ℝ V) :
    Distribution ℝ V :=
  -∑ i : Fin n, ∑ j : Fin n, D {i} (mulDist h (coefficientEntry hA i j) (D {j} T))

private theorem firstDerivative_distribution (w : H ℝ V 1) (j : Fin n) :
    D {j} (regularDistribution V (hUnderlying V 1 w)) =
      regularDistribution V (hFirstDerivative w j) :=
  P102.U4.sobolev_derivative_distribution V 1 2 (hToW ℝ V 1 w) ⟨{j}, by simp⟩

private theorem hGradient_repr (w : H ℝ V 1) :
    (hGradient w : Space n → Space n) =ᵐ[domainMeasure V]
      fun x => WithLp.toLp 2 (fun j => hFirstDerivative w j x) :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 600000 in
private theorem weakEquation_iff {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (h : InteriorH2.RelativelyCompactIn V Ω)
    (w : H ℝ V 1) (f : Space n → ℝ) (hf : MemLp f 2 (domainMeasure V)) :
    WeakEquation V A w f ↔
      operator hA (subdomain h) (regularDistribution V (hUnderlying V 1 w)) =
        regularDistribution V f := by
  have hpair (φ : Test ℝ V) :
      operator hA (subdomain h) (regularDistribution V (hUnderlying V 1 w)) φ =
        ∫ x in V, inner ℝ (A x (hGradient w x)) (gradient φ x) := by
    let a := coefficientEntry hA
    let F (i j : Fin n) (x : Space n) := (a i j).val x * hFirstDerivative w j x
    let ψ (i : Fin n) := testPartialWord V [i] φ
    have hF (i j : Fin n) : LocallyIntegrableOn (F i j) V volume :=
      memLp_locallyIntegrable (coefficient_mul_memLp h (a i j)
        (MeasureTheory.Lp.memLp (hFirstDerivative w j)))
    have hFi (i j : Fin n) : Integrable (fun x => F i j x * ψ i x) (domainMeasure V) := by
      have hi := ((ψ i).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) (hF i j)).restrict
        (s := (V : Set (Space n)))
      exact hi.congr (Eventually.of_forall fun x => mul_comm (ψ i x) (F i j x))
    have hmatrix (x : Space n) (z : Space n) (i : Fin n) :
        A x z i = ∑ j : Fin n, (a i j).val x * z j := by
      nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (A x (∑ j, z j • coordinate n j)) = _
      simp only [map_sum, map_smul, smul_eq_mul, coefficientEntry, a]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinner : ∀ᵐ x ∂domainMeasure V,
        inner ℝ (A x (hGradient w x)) (gradient φ x) =
          ∑ i : Fin n, ∑ j : Fin n, F i j x * ψ i x := by
      filter_upwards [hGradient_repr w] with x hx
      simp only [PiLp.inner_apply, hx, gradient, RCLike.inner_apply,
        RCLike.conj_to_real, hmatrix, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hψ := congrFun (testPartialWord_coe V [i] φ) x
      change ψ i x = fderiv ℝ φ x (coordinate n i) at hψ
      rw [← hψ]
      change ψ i x * ((a i j).val x * hFirstDerivative w j x) = _
      exact mul_comm _ _
    rw [integral_congr_ae hinner, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hFi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hFi _ j)]
    unfold operator
    simp only [neg_apply, sum_apply, firstDerivative_distribution]
    have hproduct (i j : Fin n) :
        mulDist (subdomain h) (coefficientEntry hA i j)
            (regularDistribution V (hFirstDerivative w j)) =
          regularDistribution V (F i j) :=
      (regular_mul (subdomain h) (a i j)
        (domainLp_locallyIntegrable V 2 (hFirstDerivative w j)) (hF i j)).symm
    simp_rw [hproduct]
    simp only [D, distributionDerivative,
      distributionPartial_singleton_apply, ← Finset.sum_neg_distrib, neg_neg]
    simp_rw [regular_pairing n ℝ V _ (hF _ _)]; rfl
  constructor
  · intro hw
    ext φ
    rw [hpair, regular_pairing n ℝ V _ (memLp_locallyIntegrable hf)]
    exact hw φ
  · intro hw φ
    rw [← hpair, hw, regular_pairing n ℝ V _ (memLp_locallyIntegrable hf)]

private theorem differentiated_operator {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (h : V ≤ Ω) (α : MultiIndex n)
    (T : Distribution ℝ V) :
    D α (operator hA h T) = operator hA h (D α T) -
      ∑ i : Fin n, ∑ j : Fin n,
        commutatorExpansion (fun a β => D {i} (mulDist h a (D β T)))
          (α.sort (· ≤ ·)) (coefficientEntry hA i j) {j} := by
  let l := α.sort (· ≤ ·)
  have hl : (l : MultiIndex n) = α := Multiset.sort_eq _ _
  have hterm (i j : Fin n) :
      D α (D {i} (mulDist h (coefficientEntry hA i j) (D {j} T))) =
      D {i} (mulDist h (coefficientEntry hA i j) (D {j} (D α T))) +
        commutatorExpansion (fun a β => D {i} (mulDist h a (D β T)))
          l (coefficientEntry hA i j) {j} := by
    have hex := productExpansion_distribution h T l (coefficientEntry hA i j) {j}
    rw [productExpansion_split, hl, D_add_index, D_comm α {j}] at hex
    rw [D_comm α {i}, hex]
    change derivativeMap {i} (_ + _) = _
    rw [map_add, commutatorExpansion_map]
    rfl
  have hneg (S : Distribution ℝ V) : D α (-S) = -D α S := map_neg (derivativeMap α) S
  simp only [operator, hneg, D_sum, hterm, Finset.sum_add_distrib]
  abel

private theorem load_represents {A : Space n → Space n →L[ℝ] Space n}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (h : InteriorH2.RelativelyCompactIn V Ω)
    {m : ℕ} (hm : 1 ≤ m)
    (α : MultiIndex n) (hα : α.card = m - 1) (T : Distribution ℝ V)
    (d : MultiIndex n → Space n → ℝ)
    (hd : ∀ β, β.card ≤ m → RepresentsLp V (d β) (D β T)) :
    RepresentsLp V (load hA α d)
      (∑ i : Fin n, ∑ j : Fin n,
        commutatorExpansion
          (fun a β => D {i} (mulDist (subdomain h) a (D β T)))
          (α.sort (· ≤ ·)) (coefficientEntry hA i j) {j}) := by
  apply RepresentsLp.sum
  intro i _
  apply RepresentsLp.sum
  intro j _
  apply commutatorExpansion_rel (RepresentsLp V) RepresentsLp.zero
    (fun h₁ h₂ => h₁.add h₂) _ _ (m - 1)
  · intro a β hb
    rw [mulDist_deriv, ← D_add_index]
    have hβ : β.card ≤ m := by omega
    have hiβ : ({i} + β : MultiIndex n).card ≤ m := by
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    exact RepresentsLp.add (RepresentsLp.mul h (coefficientPartial i a) (hd β hβ))
      (RepresentsLp.mul h a (hd ({i} + β) hiβ))
  · simp [hα]

theorem differentiatedEquation : Spec.differentiatedEquation := by
  classical
  intro n hn Ω A hA m u hm hu heq α hα
  choose d hdH hdD using fun (β : MultiIndex n) (hβ : β.card ≤ m) =>
    SobolevDerivatives.derivative hn hu β hβ
  let fD (β : MultiIndex n) : Space n → ℝ :=
    if hβ : β.card ≤ m then d β hβ else 0
  have hder (β : MultiIndex n) (hβ : β.card ≤ m) :
      LocallyH Ω (m - β.card) (fD β) ∧ RepresentsDerivative Ω β u (fD β) := by
    simpa only [fD, dite_eq_left hβ] using And.intro (hdH β hβ) (hdD β hβ)
  have hfunctions β (hβ : β.card ≤ m) :
      LocallyMemLp Ω 2 (fD β) ∧ RepresentsDerivative Ω β u (fD β) :=
    ⟨SobolevDerivatives.locallyMemLp_of_locallyH (hder β hβ).1, (hder β hβ).2⟩
  have huLp := SobolevDerivatives.locallyMemLp_of_locallyH hu
  have hu1 : LocallyH Ω 1 u := by
    refine SobolevDerivatives.reconstruct hn huLp ?_
    intro β hβ
    exact ⟨fD β, hfunctions β (hβ.trans hm)⟩
  have hαle : α.card ≤ m := by omega
  have hv := (hder α hαle).1
  rw [show m - α.card = 1 by omega] at hv
  let f := load hA α fD
  have hlocal (V : Domain n) (hV : InteriorH2.RelativelyCompactIn V Ω) :
      RepresentsLp V f (∑ i : Fin n, ∑ j : Fin n,
        commutatorExpansion (fun a β => D {i}
          (mulDist (subdomain hV) a (D β (regularDistribution V u))))
          (α.sort (· ≤ ·)) (coefficientEntry hA i j) {j}) := by
    apply load_represents hA hV hm α hα
    intro β hβ
    obtain ⟨hlp, hrep⟩ := hfunctions β hβ
    refine ⟨hlp V hV, ?_⟩
    exact (SobolevDerivatives.restrictDerivative (subdomain hV)
      (huLp.locallyIntegrableOn (by norm_num)) (hlp.locallyIntegrableOn (by norm_num)) hrep).symm
  refine ⟨fD α, f, hv, (hder α hαle).2, fun V hV => (hlocal V hV).1, ?_, fD,
    hfunctions, rfl, rfl⟩
  intro V hV w hw
  obtain ⟨w₀, hw₀⟩ := hu1 V hV
  have e₀ : regularDistribution V (hUnderlying V 1 w₀) = regularDistribution V u :=
    (regular_injectivity n ℝ V _ _ (domainLp_locallyIntegrable V 2 _)
      (memLp_locallyIntegrable (huLp V hV))).mpr hw₀
  have e₁ : regularDistribution V (hUnderlying V 1 w) = D α (regularDistribution V u) := by
    refine ((regular_injectivity n ℝ V _ _ (domainLp_locallyIntegrable V 2 _)
      (memLp_locallyIntegrable ((hfunctions α hαle).1 V hV))).mpr hw).trans ?_
    exact (SobolevDerivatives.restrictDerivative (subdomain hV)
      (huLp.locallyIntegrableOn (by norm_num))
      ((hfunctions α hαle).1.locallyIntegrableOn (by norm_num)) (hder α hαle).2).symm
  have hzero := (weakEquation_iff hA hV w₀ 0 MemLp.zero).mp (heq V hV w₀ hw₀)
  rw [e₀, regular_zero] at hzero
  have hdiff := differentiated_operator hA (subdomain hV) α (regularDistribution V u)
  rw [hzero, D_zero, ← (hlocal V hV).2] at hdiff
  apply (weakEquation_iff hA hV w f (hlocal V hV).1).mpr
  rw [e₁]
  exact sub_eq_zero.mp hdiff.symm

end Geo0701.DifferentiatedEquation
