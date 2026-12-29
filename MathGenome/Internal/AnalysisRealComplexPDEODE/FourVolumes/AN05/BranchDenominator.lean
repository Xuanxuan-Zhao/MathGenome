import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BranchDenominator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Batteries.Tactic.OpenPrivate

noncomputable section
open Polynomial Filter Topology Set
namespace FourVolumes.AN05.Sheets
open private fullProduct prodDegree prodBound prodDiff formData discConnected from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
open private BoundedExtension.openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
namespace Denominator
open scoped Classical
variable {n d q : ℕ} {α β : Type}

def weight (L : Finset α) (t : α → ℂ) (i : α) :=
  ∏ j ∈ L.erase i, (t i - t j)

def coefficient (L : Finset α) (t f : α → ℂ) (j : ℕ) : ℂ :=
  (-1)^(L.card * (L.card-1) / 2) *
    ∑ i ∈ L, (f i * ∏ k ∈ L.erase i, weight L t k) *
      (∏ k ∈ L.erase i, (X - C (t k))).coeff j

lemma discr_prod (L : Finset α) (t : α → ℂ) (pos : 0 < L.card) :
    (∏ i ∈ L, (X - C (t i))).discr =
      (-1)^(L.card * (L.card-1) / 2) * ∏ i ∈ L, weight L t i := by
  let Q := ∏ i ∈ L, (X - C (t i))
  have hd : Q.natDegree = L.card := prodDegree L t
  have hm : Q.Monic := monic_prod_X_sub_C t L
  have h := resultant_deriv (f := Q) (natDegree_pos_iff_degree_pos.mp (hd.symm ▸ pos))
  have E : Q.resultant Q.derivative Q.natDegree (Q.natDegree-1) = ∏ i ∈ L, weight L t i := by
    refine (resultant_prod_left L (fun i => X - C (t i)) Q.derivative _
      (by simp) (natDegree_derivative_le Q)).trans ?_
    apply Finset.prod_congr rfl
    intro i hi
    rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (natDegree_derivative_le Q)]
    have e : Q = (X - C (t i)) * ∏ k ∈ L.erase i, (X - C (t k)) :=
      (Finset.mul_prod_erase L (fun k => X - C (t k)) hi).symm
    rw [e]
    simp [derivative_mul,eval_prod,weight]
  rw [E,hd,hm.leadingCoeff,mul_one] at h
  rw [h,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

lemma interpolate (L : Finset α) (t f : α → ℂ) {x : α} (hx : x ∈ L) :
    ∑ j ∈ Finset.range L.card, coefficient L t f j * t x ^ j =
      (∏ i ∈ L, (X - C (t i))).discr * f x := by
  have pos := Finset.card_pos.mpr ⟨x,hx⟩
  rw [discr_prod _ _ pos,mul_assoc]
  simp only [coefficient,mul_assoc,Finset.sum_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [← eval_eq_sum_range' (p := ∏ k ∈ L.erase x, (X - C (t k))) (by
      rw [prodDegree,Finset.card_erase_of_mem hx]; omega),eval_prod]
    simp only [eval_sub,eval_X,eval_C]
    change f x * (_ * weight L t x) = _
    rw [← Finset.mul_prod_erase L (weight L t) hx]
    ring
  · intro i hi ne
    rw [← eval_eq_sum_range' (p := ∏ k ∈ L.erase i, (X - C (t k))) (by
      rw [prodDegree,Finset.card_erase_of_mem hi]; omega),eval_prod,
      Finset.prod_eq_zero (f := fun k => eval (t x) (X - C (t k))) (Finset.mem_erase.mpr ⟨Ne.symm ne,hx⟩) (by simp)]
    simp


lemma reindex (L : Finset α) (u : α → β) (hu : Function.Injective u) (t f : β → ℂ) (j : ℕ) :
    coefficient (L.image u) t f j = coefficient L (t ∘ u) (f ∘ u) j := by
  unfold coefficient
  rw [Finset.card_image_of_injective _ hu,Finset.sum_image hu.injOn]
  simp only [weight,← Finset.image_erase hu,Finset.prod_image hu.injOn,Function.comp_apply]

lemma diffProduct (L : Finset α) (f : α → Cn d → ℂ) {z : Cn d}
    (hf : ∀ i, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ L, f i y) z := by
  induction L using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert i L hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

lemma diffCoeff (L : Finset α) (t f : α → Cn d → ℂ) {z : Cn d}
    (ht : ∀ i, DifferentiableAt ℂ (t i) z) (hf : ∀ i, DifferentiableAt ℂ (f i) z) (j : ℕ) :
    DifferentiableAt ℂ (fun y => coefficient L (fun i => t i y) (fun i => f i y) j) z := by
  unfold coefficient weight
  apply DifferentiableAt.mul (differentiableAt_const _)
  apply DifferentiableAt.fun_sum
  intro i _
  refine DifferentiableAt.mul ((hf i).mul ?_) (prodDiff _ t ht j)
  apply diffProduct
  intro k
  apply diffProduct
  intro l
  exact (ht k).sub (ht l)

lemma productBound (L : Finset α) (v : α → ℂ) {M : ℝ} (h : ∀ i ∈ L, ‖v i‖ ≤ M) :
    ‖∏ i ∈ L, v i‖ ≤ M^L.card := by
  rw [norm_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

lemma coeffBound (L : Finset α) (t f : α → ℂ) {M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (ht : ∀ i ∈ L, ‖t i‖ ≤ M) (hf : ∀ i ∈ L, ‖f i‖ ≤ N) (j : ℕ) :
    ‖coefficient L t f j‖ ≤ L.card * (N * ((M+M)^(L.card-1))^(L.card-1) * (1+M)^(L.card-1)) := by
  unfold coefficient
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_mul]
  have e := Finset.card_erase_of_mem hi
  refine mul_le_mul (mul_le_mul (hf i hi) ?_ (norm_nonneg _) hn) ?_ (norm_nonneg _) (by positivity)
  · refine (productBound _ _ (M := (M+M)^(L.card-1)) ?_).trans_eq (by rw [e])
    intro k hk
    have hk' := Finset.mem_of_mem_erase hk
    exact (productBound (L.erase k) (fun l => t k - t l) (M := M+M)
      (fun l hl => (norm_sub_le _ _).trans (add_le_add (ht k hk')
        (ht l (Finset.mem_of_mem_erase hl))))).trans_eq (by rw [Finset.card_erase_of_mem hk'])
  · refine (prodBound _ t hm (fun k hk => ht k (Finset.mem_of_mem_erase hk)) j).trans_eq (by rw [e])

section Branch
variable {y : Cn n}

lemma orderIdeal (A B : AnalyticSetGerm y) :
    A ≤ B ↔ germVanishingIdeal B ≤ germVanishingIdeal A := by
  obtain ⟨_,Z,_,_,ea⟩ := A.property
  obtain ⟨U,W,hy,hw,eb⟩ := B.property
  have E : A ≤ B ↔ ∀ᶠ x in 𝓝 y, x ∈ Z → x ∈ W := by
    change A.val ≤ B.val ↔ _
    rw [← ea,← eb]
    rfl
  rw [E]
  constructor
  · rintro h ⟨_,f,_,rfl⟩ hf
    change Germ.LiftRel (fun p c => p → c = 0) B.val (f : Germ (𝓝 y) ℂ) at hf
    change Germ.LiftRel (fun p c => p → c = 0) A.val (f : Germ (𝓝 y) ℂ)
    rw [← eb] at hf
    rw [← ea]
    exact (h.and hf).mono fun x hx hz => hx.2 (hx.1 hz)
  · intro h
    obtain ⟨V,o,hv,_,k,g,hg,e⟩ := hw.2.2 y hy
    have H (i : Fin k) : ∀ᶠ x in 𝓝 y, x ∈ Z → g i x = 0 := by
      have H := @h (ambientGerm (g i) o (hg i) y hv)
      change Germ.LiftRel (fun p c => p → c = 0) B.val (g i : Germ (𝓝 y) ℂ) →
        Germ.LiftRel (fun p c => p → c = 0) A.val (g i : Germ (𝓝 y) ℂ) at H
      rw [← ea,← eb] at H
      exact H ((o.eventually_mem hv).mono fun x hx hw => (e x hx).mp hw i)
    filter_upwards [o.mem_nhds hv,eventually_all.mpr H] with x hx h hz
    exact (e x hx).mpr fun i => h i hz

lemma cut (A : AnalyticSetGerm y) (Z : Set (Cn n)) (ea : RepresentsGerm A Z)
    (f : Cn n → ℂ) {U} (o : IsOpen U) (hy : y ∈ U) (hf : HolomorphicOn f U) :
    ∃ B : AnalyticSetGerm y, RepresentsGerm B {x ∈ Z | f x = 0} := by
  obtain ⟨V,W,hv,hw,e⟩ := A.property
  obtain ⟨D,od,hd,_,k,g,hg,eq⟩ := hw.2.2 y hv
  let L := D ∩ U
  have ol := od.inter o
  have hl : y ∈ L := ⟨hd,hy⟩
  have E := Germ.coe_eq.mp (e.trans ea.symm)
  let T := {x ∈ L | x ∈ W ∧ f x = 0}
  have H : IsAnalyticSubset L T := by
    refine ⟨ol,fun _ h => h.1,fun x hx => ⟨L,ol,hx,Subset.rfl,k+1,Fin.cons f g,?_,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (holomorphicIff ol).2 ((powerDifferentiable hf).mono inter_subset_right)
      | succ i => exact (holomorphicIff ol).2 ((powerDifferentiable (hg i)).mono inter_subset_left)
    · intro z hz
      simp [T,hz,eq z hz.1,Fin.forall_fin_succ,and_comm]
  refine ⟨⟨_,L,T,hl,H,rfl⟩,Germ.coe_eq.mpr ?_⟩
  filter_upwards [ol.mem_nhds hl,E] with x hx ex
  change (x ∈ W) = (x ∈ Z) at ex
  exact propext ⟨fun h => ⟨hx,ex.mpr h.1,h.2⟩,fun h => ⟨ex.mp h.2.1,h.2.2⟩⟩

lemma avoidMul (T : AnalyticSetGerm y) (ht : IrreducibleGerm T)
    (f g : germRing y) (hf : f ∉ germVanishingIdeal T) (hg : g ∉ germVanishingIdeal T) :
    f*g ∉ germVanishingIdeal T := by
  obtain ⟨_,Z,_,_,e⟩ := T.property
  rcases f with ⟨_,f,⟨U,o,hy,H⟩,rfl⟩
  rcases g with ⟨_,g,⟨V,p,hz,K⟩,rfl⟩
  obtain ⟨A,ea⟩ := cut T Z e f o hy H
  obtain ⟨B,eb⟩ := cut T Z e g p hz K
  unfold RepresentsGerm at ea eb
  intro h
  change Germ.LiftRel (fun p c => p → c = 0) T.val ((fun x => f x * g x) : Germ (𝓝 y) ℂ) at h
  rw [← e] at h
  apply ht.2 A B
  · change A.val < T.val
    rw [← ea,← e]
    refine lt_of_le_not_ge (Eventually.of_forall fun x hx => hx.1) fun l => hf ?_
    change Germ.LiftRel (fun p c => p → c = 0) T.val (f : Germ (𝓝 y) ℂ)
    rw [← e]
    exact Eventually.mono l fun x hx hz => (hx hz).2
  · change B.val < T.val
    rw [← eb,← e]
    refine lt_of_le_not_ge (Eventually.of_forall fun x hx => hx.1) fun l => hg ?_
    change Germ.LiftRel (fun p c => p → c = 0) T.val (g : Germ (𝓝 y) ℂ)
    rw [← e]
    exact Eventually.mono l fun x hx hz => (hx hz).2
  · rw [← ea,← eb,← e]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with x hx
    exact propext ⟨fun h => h.elim And.left And.left,fun hz =>
      (mul_eq_zero.mp (hx hz)).imp (And.intro hz) (And.intro hz)⟩

lemma branches (S T : AnalyticSetGerm y) (ht : GermBranch S T)
    (Z B : Set (Cn n)) (es : RepresentsGerm S Z) (et : RepresentsGerm T B)
    (h : Cn n → ℂ) (dense : Z ⊆ closure {x ∈ Z | h x ≠ 0}) :
    ∃ᶠ x in 𝓝 y, x ∈ B ∧ h x ≠ 0 := by
  let : IsNoetherianRing (Rn n) := (isNoetherianRing_iff_ideal_fg _).2 (germNoetherian n)
  let : IsNoetherianRing (germRing y) := isNoetherianRing_of_surjective (Rn n) _
    (translateGerm 0 y) (SpaceCharts.translate_onto 0 y)
  have wf : WellFounded ((· < ·) : AnalyticSetGerm y → AnalyticSetGerm y → Prop) := by
    apply Subrelation.wf (r := InvImage (· > ·) (@germVanishingIdeal n y)) _ (InvImage.wf _ wellFounded_gt)
    intro A B h
    exact lt_of_le_not_ge ((orderIdeal A B).mp h.le) fun l => h.not_ge ((orderIdeal B A).mpr l)
  unfold RepresentsGerm at es et
  intro bad
  have sep (A : AnalyticSetGerm y) (ha : A ≤ S) :
      ∃ f : germRing y, f ∉ germVanishingIdeal T ∧
        Germ.LiftRel (fun p v => p → v = 0)
          (Germ.map₂ And A.val ((fun x => h x ≠ 0) : Germ (𝓝 y) Prop)) f.val := by
    induction A using wf.induction with
    | h A ih =>
      by_cases l : T ≤ A
      · have ne : A.val ≠ Germ.const False := by
          intro e
          apply ht.1.1
          apply le_antisymm (e ▸ (show T.val ≤ A.val from l))
          rw [← et]
          exact Eventually.of_forall fun _ => False.elim
        by_cases irr : IrreducibleGerm A
        · have e := ht.2.2 A irr l ha
          subst A
          refine ⟨1,?_,?_⟩
          · intro H
            change Germ.LiftRel (fun p c => p → c = 0) T.val ((fun _ : Cn n => (1 : ℂ)) : Germ (𝓝 y) ℂ) at H
            rw [← et] at H
            apply ht.1.1
            rw [← et]
            exact Germ.coe_eq.mpr (Eventually.mono H fun x hx =>
              propext ⟨fun b => one_ne_zero (hx b),False.elim⟩)
          · rw [← et]
            exact bad.mono fun x hx h => (hx h).elim
        unfold IrreducibleGerm at irr
        push Not at irr
        obtain ⟨C,D,hc,hd,e⟩ := irr ne
        obtain ⟨f,hf,F⟩ := ih C hc (hc.le.trans ha)
        obtain ⟨g,hg,G⟩ := ih D hd (hd.le.trans ha)
        refine ⟨f*g,avoidMul T ht.1 f g hf hg,?_⟩
        obtain ⟨_,W,_,_,ew⟩ := C.property
        obtain ⟨_,U,_,_,eu⟩ := D.property
        rcases f with ⟨_,f,_,rfl⟩
        rcases g with ⟨_,g,_,rfl⟩
        rw [← e,← ew,← eu]
        rw [← ew] at F
        rw [← eu] at G
        exact (Eventually.and F G).mono fun x hx p => mul_eq_zero.mpr
          (p.1.imp (fun k => hx.1 ⟨k,p.2⟩) (fun k => hx.2 ⟨k,p.2⟩))
      · rw [orderIdeal] at l
        obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp l
        refine ⟨f,hf',?_⟩
        obtain ⟨_,W,_,_,ew⟩ := A.property
        rcases f with ⟨_,f,_,rfl⟩
        change Germ.LiftRel (fun p c => p → c = 0) A.val (f : Germ (𝓝 y) ℂ) at hf
        rw [← ew] at hf ⊢
        exact Eventually.mono hf fun x hx p => hx p.1
  obtain ⟨⟨_,f,⟨U,o,hy,H⟩,rfl⟩,hf,F⟩ := sep S le_rfl
  apply hf
  apply (orderIdeal _ _).mp ht.2.1
  change Germ.LiftRel (fun p c => p → c = 0) S.val (f : Germ (𝓝 y) ℂ)
  rw [← es] at F ⊢
  have E : ∀ᶠ x in 𝓝 y, x ∈ Z ∧ h x ≠ 0 → f x = 0 := F
  filter_upwards [eventually_eventually_nhds.mpr E,o.mem_nhds hy] with x hx hu hz
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense hz)
  exact tendsto_nhds_unique ((powerDifferentiable H).continuousOn.continuousAt
    (o.mem_nhds hu)).continuousWithinAt (tendsto_const_nhds.congr'
      ((eventually_nhdsWithin_iff.mpr hx : ∀ᶠ z in 𝓝[{z ∈ Z | h z ≠ 0}] x, f z = 0).mono
        fun z e => e.symm))

end Branch

section Geometry
variable {Z : Set (Cn n)} {π : Cn n → Cn d} {y : Cn n}

lemma regular (hp : Differentiable ℂ π) (hy : y ∈ Z)
    {V : Set (Cn d)} (hv : π y ∈ V) (f : Fin q → Cn d → Cn n)
    (hf : ∀ i, HolomorphicMapOn (f i) V)
    (he : ∀ z ∈ V, Function.Injective (fun i => f i z) ∧
      range (fun i => f i z) = Z ∩ π ⁻¹' {z}) :
    ReducedRegularAt Z y d := by
  have mem (i) (z) (hz : z ∈ V) : f i z ∈ Z ∧ π (f i z) = z := by
    change f i z ∈ Z ∩ π ⁻¹' {z}
    rw [← (he z hz).2]
    exact ⟨i,rfl⟩
  have hy' : y ∈ range (fun i => f i (π y)) := by
    rw [(he _ hv).2]
    exact ⟨hy,rfl⟩
  obtain ⟨i,hi⟩ := hy'
  have ov := (hf i).1
  have ct (j) : ContinuousAt (f j) (π y) :=
    continuousAt_pi.mpr fun l => (powerDifferentiable ((hf j).2 l)).continuousOn.continuousAt
      (ov.mem_nhds hv)
  let A := (range (fun j => f j (π y))) \ {y}
  obtain ⟨U,W,ou,ow,hU,hw,dis⟩ := ((finite_range (fun j => f j (π y))).sdiff (t := {y})).isCompact.separation_of_notMem
    (x := y) (by simp)
  have E : ∀ᶠ z in 𝓝 (π y), z ∈ V ∧ f i z ∈ W ∧ ∀ j, j ≠ i → f j z ∈ U := by
    refine (ov.eventually_mem hv).and (((ct i).eventually (ow.eventually_mem (show f i (π y) ∈ W from by rw [show f i (π y) = y from hi]; exact hw))).and
      (eventually_all.mpr fun j => ?_))
    by_cases e : j = i
    · exact Eventually.of_forall fun _ h => (h e).elim
    have h : f j (π y) ≠ y := fun h => e ((he _ hv).1 (h.trans hi.symm))
    exact ((ct j).eventually (ou.eventually_mem (hU ⟨⟨j,rfl⟩,h⟩))).mono fun _ h _ => h
  obtain ⟨D,sub,o,hd⟩ := mem_nhds_iff.mp E
  have O := ow.inter (o.preimage hp.continuous)
  refine ⟨hy,W ∩ π ⁻¹' D,D,π,f i,⟨hw,hd⟩,⟨O,fun j => (holomorphicIff O).2
    (fun x _ => (differentiableAt_pi.mp (hp x) j).differentiableWithinAt)⟩,
    ⟨o,fun j => (holomorphicIff o).2 ((powerDifferentiable ((hf i).2 j)).mono
      (fun z hz => (sub hz).1))⟩,fun _ h => h.1.2,?_,?_,fun z hz => (mem i z (sub hz).1).2⟩
  · intro z hz
    obtain ⟨h,e⟩ := mem i z (sub hz).1
    exact ⟨⟨(sub hz).2.1,show π (f i z) ∈ D from e.symm ▸ hz⟩,h⟩
  · intro x hx
    have h := sub hx.1.2
    have ex : x ∈ range (fun j => f j (π x)) := by rw [(he _ h.1).2]; exact ⟨hx.2,rfl⟩
    obtain ⟨j,hj⟩ := ex
    by_cases e : j = i
    · exact e ▸ hj
    exact (Set.disjoint_left.mp dis (h.2.2 j e) (show f j (π x) ∈ W from by rw [show f j (π x) = x from hj]; exact hx.1.1)).elim

lemma isolate (hp : Continuous π) {D : Set (Cn d)} (o : IsOpen D) (hd : π y ∈ D)
    (proper : ∀ K ⊆ D, IsCompact K → IsCompact (Z ∩ π ⁻¹' K))
    (fin : (Z ∩ π ⁻¹' {π y}).Finite) {V : Set (Cn n)} (ov : IsOpen V) (hy : y ∈ V) :
    ∃ A B : Set (Cn n), IsOpen A ∧ IsOpen B ∧ y ∈ A ∧ A ⊆ V ∧ Disjoint B A ∧
      ∃ L : Set (Cn d), IsOpen L ∧ π y ∈ L ∧ L ⊆ D ∧ ∀ x ∈ Z, π x ∈ L → x ∈ A ∪ B := by
  obtain ⟨B,W,ob,ow,sub,hw,dis⟩ := (fin.sdiff (t := {y})).isCompact.separation_of_notMem (x := y) (by simp)
  let A := W ∩ V
  have oa := ow.inter ov
  have ha : y ∈ A := ⟨hw,hy⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hd)
  let K := Z ∩ π ⁻¹' Metric.closedBall (π y) r
  have cl := (((proper _ hs (isCompact_closedBall _ _)).diff (oa.union ob)).image hp).isClosed
  have hn : π y ∉ π '' (K \ (A ∪ B)) := by
    rintro ⟨x,⟨hx,h⟩,e⟩
    by_cases ex : x = y
    · exact h (.inl (ex.symm ▸ ha))
    exact h (.inr (sub ⟨⟨hx.1,e⟩,ex⟩))
  refine ⟨A,B,oa,ob,ha,inter_subset_right,dis.mono_right inter_subset_left,
    _,Metric.isOpen_ball.inter cl.isOpen_compl,⟨Metric.mem_ball_self hr,hn⟩,
    fun _ h => hs (Metric.ball_subset_closedBall h.1),?_⟩
  intro x hx h
  by_contra bad
  exact h.2 ⟨x,⟨⟨hx,Metric.ball_subset_closedBall h.1⟩,bad⟩,rfl⟩

end Geometry

lemma liftCoefficients {D : Set (Cn d)} (δ : Cn d → ℂ)
    (ha : IsAnalyticSubset D {z ∈ D | δ z = 0})
    (hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ {z ∈ D | δ z = 0})
    (L : Cn d → Finset (Cn n)) (t f : Cn n → ℂ) (ht : Differentiable ℂ t)
    {M N : ℝ} (hm : 0 ≤ M) (hn' : 0 ≤ N)
    (hb : ∀ z ∈ D, δ z ≠ 0 → ∀ x ∈ L z, ‖t x‖ ≤ M ∧ ‖f x‖ ≤ N)
    (loc : ∀ z ∈ D, δ z ≠ 0 → ∃ u : Fin q → Cn d → Cn n,
      (∀ i, DifferentiableAt ℂ (u i) z ∧ DifferentiableAt ℂ (f ∘ u i) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun i => u i w) ∧
        L w = Finset.univ.image (fun i => u i w))
    (hd : ∀ z ∈ D, δ z ≠ 0 → (∏ i ∈ L z, (X - C (t i))).discr = δ z) :
    ∃ F : ℕ → Cn d → ℂ, (∀ j, HolomorphicOn (F j) D) ∧
      ∀ z ∈ D, δ z ≠ 0 → ∀ x ∈ L z,
        ∑ j ∈ Finset.range q, F j z * t x ^ j = δ z * f x := by
  let O := D \ {z ∈ D | δ z = 0}
  have nz {z} (h : z ∈ O) : δ z ≠ 0 := fun e => h.2 ⟨h.1,e⟩
  have card (z) (hz : z ∈ O) : (L z).card = q := by
    obtain ⟨u,_,hu⟩ := loc z hz.1 (nz hz)
    rw [hu.self_of_nhds.2,Finset.card_image_of_injective _ hu.self_of_nhds.1]
    simp
  let c (j : ℕ) (z : Cn d) := coefficient (L z) t f j
  have hc (j) : HolomorphicOn (c j) O := by
    apply (holomorphicIff (BoundedExtension.openDiff ha)).mpr
    intro z hz
    obtain ⟨u,h,hu⟩ := loc z hz.1 (nz hz)
    apply DifferentiableAt.differentiableWithinAt
    refine (diffCoeff Finset.univ (fun i => t ∘ u i) (fun i => f ∘ u i)
      (fun i => (ht _).comp z (h i).1) (fun i => (h i).2) j).congr_of_eventuallyEq ?_
    filter_upwards [hu] with w hw
    unfold c
    rw [hw.2]
    convert reindex Finset.univ _ hw.1 t f j using 1 <;> congr 2
    apply Subsingleton.elim
  have extend (j) : ∃ F, HolomorphicOn F D ∧ EqOn F (c j) O := by
    obtain ⟨F,h,e,_⟩ := boundedExtension ha hn (hc j) (by
      intro x _
      refine ⟨q * (N * ((M+M)^(q-1))^(q-1) * (1+M)^(q-1)),?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have H := hb z hz.1 (nz hz)
      exact (coeffBound _ t f hm hn' (fun i hi => (H i hi).1) (fun i hi => (H i hi).2) j).trans_eq
        (by rw [card z hz]))
    exact ⟨F,h,e⟩
  choose F hF e using extend
  refine ⟨F,hF,fun z hz ne x hx => ?_⟩
  have ho : z ∈ O := ⟨hz,fun h => ne h.2⟩
  have E := interpolate _ t f hx
  rw [card z ho,hd z hz ne] at E
  exact (Finset.sum_congr rfl fun j _ => congrArg (· * t x ^ j) (e j ho)).trans E

lemma agree {W Z : Set (Cn n)} {x : Cn n} {G H : Cn n → ℂ}
    (hx : x ∈ closure Z) (hw : W ∈ 𝓝 x) (hG : ContinuousAt G x)
    (hH : ContinuousAt H x) (e : EqOn G H (W ∩ Z)) : G x = H x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique_of_eventuallyEq (hG.continuousWithinAt (s := Z)) hH.continuousWithinAt
    ((eventually_mem_set.mpr (inter_mem (mem_nhdsWithin_of_mem_nhds hw) self_mem_nhdsWithin)).mono
      fun _ h => e h)

open GermSeries in
lemma exceptional {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (s : Polyradius d) (hδ : HolomorphicOn (rep (projectionDelta a.Q)) (polydisc 0 s))
    {D : Set (Cn d)} (o : IsOpen D) (sub : D ⊆ polydisc 0 s) :
    let E := {z ∈ D | rep (projectionDelta a.Q) z = 0}
    IsAnalyticSubset D E ∧ ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ E := by
  let δ := rep (projectionDelta a.Q)
  constructor
  · refine ⟨o,fun _ h => h.1,fun z hz => ⟨D,o,hz,Subset.rfl,1,fun _ => δ,
      fun _ => (holomorphicIff o).2 ((powerDifferentiable hδ).mono sub),?_⟩⟩
    exact fun y hy => ⟨fun h _ => h.2,fun h => ⟨hy,h 0⟩⟩
  intro x hx bad
  have H := identityOnDomain (discOpen s) (discConnected s) hδ
    ((holomorphicIff (discOpen s)).2 (differentiableOn_const (0 : ℂ)))
    o.connectedComponentIn ⟨x,mem_connectedComponentIn hx⟩
    ((connectedComponentIn_subset D x).trans sub) (fun _ h => (bad h).2)
  apply a.nonzero
  apply Subtype.ext
  rw [← rep_eq]
  exact Germ.coe_eq.mpr (((discOpen s).eventually_mem (discZero s)).mono fun _ h => H h)

end Denominator
open Denominator

set_option maxHeartbeats 2000000 in
theorem branchDenominator_conditional : Expected.branchDenominator := by
  classical
  intro n d P b a c k g r s
  dsimp only
  let π := base b
  let D := polydisc 0 s
  let δ := rep (projectionDelta a.Q)
  let t := form b c
  let Z := (π ⁻¹' D ∩ tube b r) ∩ locus g
  let R := {x | ∃ m, ReducedRegularAt Z x m}
  let h := δ ∘ π
  intro H dense
  obtain ⟨_,hδ,_,mon,_,proper,fin,_,sheets⟩ := H
  have hp : Differentiable ℂ π := base_diff b
  have od : IsOpen D := GermSeries.discOpen s
  have oh := od.preimage hp.continuous
  have hh : HolomorphicOn h (π ⁻¹' D) := (holomorphicIff oh).2
    ((powerDifferentiable hδ).comp hp.differentiableOn fun _ e => e)
  have reg (x) (hx : x ∈ Z) (ne : δ (π x) ≠ 0) : x ∈ R := by
    obtain ⟨V,hv,_,u,hu,e⟩ := (sheets _ hx.1.1 ne).2
    exact ⟨d,regular hp hx hv u hu e⟩
  refine ⟨hh,fun y hy => ⟨fun S T e ht B et => branches S T ht Z B e et h dense,?_⟩⟩
  intro f V ov hv bound localF
  obtain ⟨N,hN⟩ := bound
  obtain ⟨A,B,oa,ob,ya,av,dis,U,ou,yu,ud,cover⟩ :=
    isolate (Z := Z) hp.continuous od hy.1.1 proper (fin _ hy.1.1) ov hv
  let F (x : Cn n) := if x ∈ A then f x else 0
  let L (z : Cn d) := if e : z ∈ D then (fin z e).toFinset else ∅
  have mem {z} (hz : z ∈ D) {x} : x ∈ L z ↔ x ∈ Z ∧ π x = z := by
    simp only [L,dite_eq_left hz,Finite.mem_toFinset]; rfl
  obtain ⟨ht,M,hm,bt⟩ := formData b c r
  have hb (z) (hz : z ∈ U) (ne : δ z ≠ 0) (x) (hx : x ∈ L z) :
      ‖t x‖ ≤ M ∧ ‖F x‖ ≤ max N 0 := by
    obtain ⟨hx',e⟩ := (mem (ud hz)).mp hx
    refine ⟨bt x hx'.1.2,?_⟩
    unfold F
    split
    · rename_i ha
      exact (hN x ⟨av ha,reg x hx' (by rw [e]; exact ne)⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  have loc (z) (hz : z ∈ U) (ne : δ z ≠ 0) : ∃ u : Fin a.q → Cn d → Cn n,
      (∀ i, DifferentiableAt ℂ (u i) z ∧ DifferentiableAt ℂ (F ∘ u i) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun i => u i w) ∧
        L w = Finset.univ.image (fun i => u i w) := by
    obtain ⟨J,hj,sub,u,hu,e⟩ := (sheets z (ud hz) ne).2
    have oj := (hu ⟨0,a.positive⟩).1
    have inside (i) (w) (hw : w ∈ J) : u i w ∈ Z ∧ π (u i w) = w := by
      change u i w ∈ Z ∩ π ⁻¹' {w}
      rw [← show range (fun i => u i w) = Z ∩ π ⁻¹' {w} from (e w hw).2]
      exact ⟨i,rfl⟩
    have re (i) (w) (hw : w ∈ J) : u i w ∈ R :=
      reg _ (inside i w hw).1 (by rw [(inside i w hw).2]; exact (sub hw).2)
    refine ⟨u,fun i => ?_,?_⟩
    · have du := ((holomorphicMapIff oj).mp (hu i)).differentiableAt (oj.mem_nhds hj)
      refine ⟨du,?_⟩
      rcases cover _ (inside i z hj).1 (by rw [(inside i z hj).2]; exact hz) with ha|hb'
      · obtain ⟨J',G,oj',hj',hg,eq⟩ := localF _ ⟨av ha,re i z hj⟩
        refine (((powerDifferentiable hg).differentiableAt (oj'.mem_nhds hj')).comp z du).congr_of_eventuallyEq ?_
        filter_upwards [oj.mem_nhds hj,du.continuousAt.eventually (oa.eventually_mem ha),
          du.continuousAt.eventually (oj'.eventually_mem hj')] with w hw hA hJ
        exact (ite_eq_left hA : F (u i w) = f (u i w)).trans (eq ⟨⟨hJ,av hA⟩,re i w hw⟩).symm
      · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [du.continuousAt.eventually (ob.eventually_mem hb')] with w hw
        exact ite_eq_right (Set.disjoint_left.mp dis hw)
    · filter_upwards [oj.mem_nhds hj] with w hw
      refine ⟨(e w hw).1,?_⟩
      ext x
      rw [mem (sub hw).1]
      change x ∈ Z ∩ π ⁻¹' {w} ↔ _
      rw [← show range (fun i => u i w) = Z ∩ π ⁻¹' {w} from (e w hw).2]
      simp [Set.mem_range]
  have hd (z) (hz : z ∈ U) (ne : δ z ≠ 0) : (∏ i ∈ L z, (X - C (t i))).discr = δ z := by
    obtain ⟨u,_,he⟩ := loc z hz ne
    have card : (L z).card = a.q := by
      rw [he.self_of_nhds.2,Finset.card_image_of_injective _ he.self_of_nhds.1]
      simp
    obtain ⟨hm',deg,disc,_⟩ := mon z (ud hz)
    have bij := (sheets z (ud hz) ne).1
    have sub : (L z : Set (Cn n)) ⊆ Z ∩ π ⁻¹' {z} := fun _ e => (mem (ud hz)).mp e
    have eq := fullProduct (L z) t (family a.Q z) hm' (deg.trans card.symm)
      (bij.injOn.mono sub) (fun _ e => bij.mapsTo (sub e))
    rw [← eq]
    exact disc
  obtain ⟨ha,hn⟩ := exceptional a s hδ ou ud
  obtain ⟨C',hc,eq⟩ := liftCoefficients δ ha hn L t F ht hm (le_max_right _ _) hb loc hd
  let W := A ∩ π ⁻¹' U
  have ow := oa.inter (ou.preimage hp.continuous)
  let G (x : Cn n) := ∑ j ∈ Finset.range a.q, C' j (π x) * t x ^ j
  have dg (x) (hx : x ∈ W) : DifferentiableAt ℂ G x := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (((powerDifferentiable (hc j)).differentiableAt
      (ou.mem_nhds hx.2)).comp x (hp x)).mul ((ht x).pow _)
  refine ⟨W,G,ow,⟨ya,yu⟩,fun _ e => av e.1,
    (holomorphicIff ow).2 (fun x hx => (dg x hx).differentiableWithinAt),?_⟩
  intro x hx
  have xw : x ∈ W := hx.1
  have xv := av xw.1
  have xz : x ∈ Z := by obtain ⟨m,e⟩ := hx.2; exact e.1
  obtain ⟨J,K,oj,hj,hk,ek⟩ := localF x ⟨xv,hx.2⟩
  have ct := (powerDifferentiable hh).continuousOn.continuousAt (oh.mem_nhds xz.1.1)
  change G x = h x * f x
  rw [← ek (show x ∈ J ∩ V ∩ R from ⟨⟨hj,xv⟩,hx.2⟩)]
  refine agree (H := h * K) (dense xz) ((ow.inter oj).mem_nhds ⟨xw,hj⟩)
    (dg x xw).continuousAt (ct.mul ((powerDifferentiable hk).continuousOn.continuousAt
      (oj.mem_nhds hj))) ?_
  intro w hw
  have wa : w ∈ A := hw.1.1.1
  have wz : w ∈ Z := hw.2.1
  have wn : δ (π w) ≠ 0 := hw.2.2
  have E := eq (π w) hw.1.1.2 wn w ((mem wz.1.1).mpr ⟨wz,rfl⟩)
  exact E.trans (congrArg (δ (π w) * ·) ((ite_eq_left wa : F w = f w).trans
    (ek ⟨⟨hw.1.2,av wa⟩,reg w wz wn⟩).symm))

end FourVolumes.AN05.Sheets

theorem _root_.«FourVolumes».«AN05».«Sheets».«branchDenominator» : _root_.«FourVolumes».«AN05».«Expected».«branchDenominator» :=
  @_root_.«FourVolumes».«AN05».«Sheets».«branchDenominator_conditional»
