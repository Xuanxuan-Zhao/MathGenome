import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FormalParameters
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AlgebraicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GermBridge
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT

noncomputable section
open Filter Topology FourVolumes.AN05 FourVolumes.AN05.GermSeries
namespace JointExpansions.AN19
open ParameterSpec
namespace Parameters
variable {n m k : ℕ} (p : affinePoint n) (e : Fin n ≃ Fin m ⊕ Fin k)
  (g : Fin k → affinePolynomials n)

lemma system_diff : Differentiable ℂ (system p e g) := by
  apply differentiable_pi.mpr
  intro j
  unfold system
  induction g j using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const _
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply ha.mul
    cases e i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem implicitCoordinates (hz : system p e g 0 = 0)
    (hj : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) :
    coordinates p e g := by
  obtain ⟨L⟩ := productCoordinatesExist m k
  have h := (holomorphicMapIff isOpen_univ).2
    ((system_diff p e g).comp L.symm.differentiable).differentiableOn
  obtain ⟨V,W,f,a,b,c,_,d,r,s,t⟩ :=
    holomorphicImplicit L (a := 0) (b := 0) h (Set.mem_univ _) hz hj
  exact ⟨V,W,f,a,b,c,d,r,s,t⟩

section Taylor
variable (φ : affinePolynomials m →+* Rn m)
  (hc : ∀ c, φ (MvPolynomial.C c) = complexGerm m c)
  (hx : ∀ i, φ (MvPolynomial.X i) = coordinateGerm i)
include hc hx in
lemma polynomial_coeff (P : affinePolynomials m) (α : Fin m →₀ ℕ) :
    coeff m (φ P) α = P.coeff α := by
  classical
  induction P using MvPolynomial.induction_on generalizing α with
  | C c =>
    rw [hc]
    have H : Represents (complexGerm m c) (fun β => if β = 0 then c else 0) := by
      refine ⟨fun _ => c,rfl,Eventually.of_forall fun z => ?_⟩
      convert (hasSum_ite_eq (0 : MultiIndex m) c) using 1
      funext β
      by_cases h : β = 0 <;> simp [h,multiPow]
    rw [(rep _).unique H, MvPolynomial.coeff_C]
    simp [Finsupp.ext_iff, funext_iff,eq_comm]
  | add a b ha hb =>
    rw [map_add,map_add,Pi.add_apply,ha,hb,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | mul_X a i ha =>
    simp only [map_mul,hx,coeff_mul,MvPolynomial.coeff_mul_X',step_le,
      Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
    have h : (α : MultiIndex m) - step i = (fun j => (α - Finsupp.single i 1 : Fin m →₀ ℕ) j) := by
      funext j
      simp [step,Finsupp.single_apply,eq_comm]
    rw [h,ha]

include hc hx in
lemma detect_order (P : affinePolynomials m) (d : ℕ)
    (h : φ P ∈ RingHom.ker (germValue (0 : Cn m)) ^ d) :
    P ∈ MvPolynomial.idealOfVars (Fin m) ℂ ^ d := by
  rw [germCoordinates] at h
  apply (MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr
  intro α ha
  rw [← polynomial_coeff φ hc hx]
  exact vanish_pow d _ h α (by rwa [← Finsupp.degree_eq_sum])
end Taylor

def restrictGraph {q : Cn m → Cn n} {V : Set (Cn m)}
    (hV : IsOpen V) (h0 : 0 ∈ V) (hq : DifferentiableOn ℂ q V) (hz : q 0 = 0) :
    Rn n →+* Rn m :=
  let ht : Tendsto q (𝓝 0) (𝓝 0) := hz ▸
    (hq.continuousOn.continuousAt (hV.mem_nhds h0)).tendsto
  { toFun := fun a => ⟨a.val.compTendsto _ ht, by
      obtain ⟨f,⟨U,o,h,F⟩,ha⟩ := a.property
      rw [← ha]
      have op := hq.continuousOn.isOpen_inter_preimage hV o
      exact ⟨f ∘ q,⟨_,op,⟨h0,by simpa [hz]⟩,(holomorphicIff op).2
        ((powerDifferentiable F).comp (hq.mono Set.inter_subset_left) (fun _ hy => hy.2))⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl }

lemma poly_val (P : affinePolynomials n) :
    (polynomialGerm p.1 P).val =
    (fun y : Cn n => MvPolynomial.eval (fun i => p.1 i + y i) P :
      Germ (𝓝 (0 : Cn n)) ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [polynomialGerm, AlgebraicSpec.polynomialGerm,
      MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C]
    rfl
  | add a b ha hb =>
    simp only [map_add, Subring.coe_add,ha,hb]
    rfl
  | mul_X a i ha =>
    simp only [map_mul, Subring.coe_mul,ha,MvPolynomial.eval_X]
    rw [show polynomialGerm p.1 (MvPolynomial.X i) = complexGerm n (p.1 i) + coordinateGerm i from MvPolynomial.eval₂Hom_X' _ _ _]
    rfl

lemma ambient_polynomial (P : affinePolynomials n) :
    ambientComparison p.1 (algebraMap _ (ambientLocal p.1) P) = polynomialGerm p.1 P :=
  IsLocalization.lift_eq _ _

set_option maxHeartbeats 800000 in
theorem graphMap
    (he : localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)))
    (h : coordinates p e g) :
    ∃ G : analyticLocal p →+* Rn m,
      anIdeal p ≤ Ideal.comap G (RingHom.ker (germValue 0)) ∧
      (∀ c, G (localComparison p (params p e (MvPolynomial.C c))) = complexGerm m c) ∧
      (∀ i, G (localComparison p (params p e (MvPolynomial.X i))) = coordinateGerm i) := by
  obtain ⟨V,W,f,hV,_,_,hf,h0,hW,hg⟩ := h
  let q : Cn m → Cn n := fun z i => Sum.elim z (f z) (e i)
  have hq : DifferentiableOn ℂ q V := by
    apply differentiableOn_pi.mpr
    intro i
    unfold q
    cases e i with
    | inl j => exact (differentiable_apply j).differentiableOn
    | inr j => exact powerDifferentiable (hf.2 j)
  have hz : q 0 = 0 := by
    funext i
    simp only [q,h0]
    cases e i <;> rfl
  let R := restrictGraph hf.1 hV hq hz
  have H : (localEquations p).map (ambientComparison p.1) ≤ RingHom.ker R := by
    rw [he,Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    change R (ambientComparison p.1 (algebraMap _ (ambientLocal p.1) (g j))) = 0
    rw [ambient_polynomial]
    apply Subtype.ext
    have ht : Tendsto q (𝓝 0) (𝓝 0) := by
      simpa [hz] using (hq.continuousOn.continuousAt (hf.1.mem_nhds hV)).tendsto
    change (polynomialGerm p.1 (g j)).val.compTendsto q ht = _
    rw [poly_val]
    exact Germ.coe_eq.mpr (show (fun z => system p e g (z,f z) j) =ᶠ[𝓝 0] (fun _ => 0)
      from (hf.1.eventually_mem hV).mono fun z a =>
        congrFun ((hg z a _ (hW a)).mpr rfl) j)
  refine ⟨Ideal.Quotient.lift _ R H,Ideal.map_le_iff_le_comap.mpr ?_,?_,?_⟩
  · rintro ⟨_,u,hu,rfl⟩ ha
    change u 0 = 0 at ha
    change u (q 0) = 0
    rwa [hz]
  · intro c
    unfold params
    rw [MvPolynomial.eval₂Hom_C]
    simp only [AlgebraicSpec.algebraicConstants,AlgebraicSpec.localComparison,RingHom.comp_apply, Ideal.Quotient.lift_mk]
    rw [ambient_polynomial p]
    simp only [polynomialGerm,AlgebraicSpec.polynomialGerm,MvPolynomial.eval₂Hom_C]
    exact Subtype.ext rfl
  · intro j
    let i := e.symm (.inl j)
    unfold params
    rw [MvPolynomial.eval₂Hom_X']
    simp only [polyMap,AlgebraicSpec.localComparison,RingHom.comp_apply, Ideal.Quotient.lift_mk]
    rw [ambient_polynomial p]
    simp only [polynomialGerm,AlgebraicSpec.polynomialGerm,map_sub,
      MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,add_sub_cancel_left]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun z => q z i) =ᶠ[𝓝 0] (fun z => z j) from
      Eventually.of_forall fun z => by simp [q,i])

section JetCriterion
variable {R : Type} [CommRing R] (I : Ideal R) (φ : affinePolynomials m →+* R)

lemma dense (gen : (MvPolynomial.idealOfVars (Fin m) ℂ).map φ = I)
    (res : ∀ x, ∃ P, x - φ P ∈ I) (d : ℕ) (x : R) :
    ∃ P, x - φ P ∈ I ^ d := by
  induction d generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := res x
    suffices ∃ b, (x - φ a) - φ b ∈ I ^ (d+1) by
      obtain ⟨b,hb⟩ := this
      exact ⟨a+b,by rw [map_add,← sub_sub]; exact hb⟩
    have hspan : x - φ a ∈ Ideal.span (φ '' (MvPolynomial.idealOfVars (Fin m) ℂ : Set _)) := by
      change x - φ a ∈ Ideal.map φ _
      rwa [gen]
    generalize x - φ a = y at hspan ⊢
    induction hspan using Submodule.span_induction with
    | mem y h => obtain ⟨b,_,rfl⟩ := h; exact ⟨b,by simp⟩
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ ha hb⟩
    | smul r u hu h =>
      obtain ⟨a,ha⟩ := ih r
      obtain ⟨b,hb⟩ := h
      have hI : u ∈ I := by rw [← gen]; exact hu
      refine ⟨a*b,?_⟩
      rw [smul_eq_mul,map_mul,show r*u - φ a * φ b =
        (r - φ a)*u + φ a*(u - φ b) by ring]
      exact Ideal.add_mem _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hI)
        (Ideal.mul_mem_left _ _ hb)

theorem jetEquiv (gen : (MvPolynomial.idealOfVars (Fin m) ℂ).map φ = I)
    (res : ∀ x, ∃ P, x - φ P ∈ I)
    (G : R →+* Rn m) (hG : I ≤ Ideal.comap G (RingHom.ker (germValue 0)))
    (hc : ∀ c, G (φ (MvPolynomial.C c)) = complexGerm m c)
    (hx : ∀ i, G (φ (MvPolynomial.X i)) = coordinateGerm i) :
    jets I φ := by
  intro d
  let F := (Ideal.Quotient.mk (I ^ d)).comp φ
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P,hP⟩ := dense I φ gen res d x
    exact ⟨P,(Ideal.Quotient.eq.mpr hP).symm⟩
  have hker : RingHom.ker F = MvPolynomial.idealOfVars (Fin m) ℂ ^ d := by
    ext P
    rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      apply detect_order (G.comp φ) hc hx P d
      have le : I ^ d ≤ Ideal.comap G (RingHom.ker (germValue 0) ^ d) := by
        rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
        exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hG) d
      exact le h
    · intro h
      rw [← gen,← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ h
  suffices ∀ J : Ideal (affinePolynomials m), J = RingHom.ker F →
      ∃ E : (affinePolynomials m ⧸ J) ≃+* (R ⧸ I ^ d), ∀ P,
        E (Ideal.Quotient.mk J P) = F P from this _ hker.symm
  rintro _ rfl
  exact ⟨RingHom.quotientKerEquivOfSurjective surj,fun _ => rfl⟩
end JetCriterion

open MvPolynomial in
lemma tangent_eval {S : Type} [CommRing S] [Algebra ℂ S]
    (x : Cn n) (ρ : affinePolynomials n →+* S)
    (hc : ∀ c, ρ (C c) = algebraMap ℂ S c)
    (hs : ∀ P Q, (ρ P - algebraMap ℂ S (eval x P)) *
        (ρ Q - algebraMap ℂ S (eval x Q)) = 0)
    (l : Module.Dual ℂ S) (P : affinePolynomials n) :
    HasDerivAt (fun t : ℂ => eval (fun i => x i +
      t * l (ρ (X i) - algebraMap ℂ S (x i))) P)
      (l (ρ P - algebraMap ℂ S (eval x P))) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [hc,eval_C,sub_self,map_zero]
    exact hasDerivAt_const _ _
  | add a b ha hb =>
    simp only [map_add,add_sub_add_comm (ρ a)]
    exact ha.add hb
  | mul_X a i ha =>
    have h := ha.mul (((hasDerivAt_id' (0 : ℂ)).mul_const
      (l (ρ (X i) - algebraMap ℂ S (x i)))).const_add (x i))
    have H := hs a (X i)
    rw [eval_X] at H
    have E : ρ a * ρ (X i) - algebraMap ℂ S (eval x a * x i) =
        x i • (ρ a - algebraMap ℂ S (eval x a)) +
        eval x a • (ρ (X i) - algebraMap ℂ S (x i)) := by
      rw [map_mul,Algebra.smul_def,Algebra.smul_def]
      linear_combination H
    simp only [map_mul,eval_X]
    rw [map_mul] at E
    rw [E,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_comm (x i)]
    simpa using! h

open MvPolynomial in
lemma tangent_zero {S : Type} [CommRing S] [Algebra ℂ S]
    (ρ : affinePolynomials n →+* S)
    (hc : ∀ c, ρ (C c) = algebraMap ℂ S c)
    (hs : ∀ P Q, (ρ P - algebraMap ℂ S (eval p.1 P)) *
        (ρ Q - algebraMap ℂ S (eval p.1 Q)) = 0)
    (hx : ∀ j, ρ (X (e.symm (.inl j))) = algebraMap ℂ S (p.1 (e.symm (.inl j))))
    (hg : ∀ j, ρ (g j) = 0)
    (hz : system p e g 0 = 0)
    (hj : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) (i : Fin n) :
    ρ (X i) - algebraMap ℂ S (p.1 i) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let u := fun i => l (ρ (X i) - algebraMap ℂ S (p.1 i))
  let v : Cn k := fun j => u (e.symm (.inr j))
  have eu (i : Fin n) : Sum.elim (0 : Cn m) v (e i) = u i := by
    obtain ⟨a,rfl⟩ := e.symm.surjective i
    cases a <;> simp [v,u,hx]
  let F := fun w => system p e g (0,w)
  have D : Differentiable ℂ F :=
    (system_diff p e g).comp (differentiable_const _ |>.prodMk differentiable_id)
  have A : HasDerivAt (fun t : ℂ => F (t • v)) 0 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have h := tangent_eval p.1 ρ hc hs l (g j)
    have z : eval p.1 (g j) = 0 := by
      have Z (i : Fin n) : Sum.elim (0 : Cn m) (0 : Cn k) (e i) = 0 := by cases e i <;> rfl
      simpa [system,Z] using congrFun hz j
    rw [hg,z,map_zero,sub_zero,map_zero] at h
    have E (t : ℂ) (a : Fin n) :
        Sum.elim (0 : Cn m) (t • v) (e a) = t * u a := by
      rw [← eu]
      cases e a <;> simp
    simpa only [F,system,E,u,Pi.zero_apply] using h
  have T : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have hv : v = 0 := by
    apply hj.1
    rw [map_zero]
    simpa using (((D _).hasFDerivAt.comp_hasDerivAt 0 T).unique A)
  change u i = 0
  rw [← eu,hv]
  cases e i <;> rfl

open MvPolynomial IsLocalRing

lemma ker_point : RingHom.ker (pointValue p.1) =
    Ideal.span (Set.range (fun i => X i - C (p.1 i) : Fin n → affinePolynomials n)) := by
  rw [pointValue_eq_eval]
  let J := Ideal.span (Set.range (fun i => X i - C (p.1 i) : Fin n → affinePolynomials n))
  apply le_antisymm
  · have E : Ideal.Quotient.mk J = ((Ideal.Quotient.mk J).comp C).comp (eval p.1) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        simp only [RingHom.comp_apply,eval_X]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
    intro P h
    change eval p.1 P = 0 at h
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    rw [E,RingHom.comp_apply,h,map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    simp

lemma ambient_max :
    (RingHom.ker (pointValue p.1)).map (algebraMap _ (ambientLocal p.1)) =
    maximalIdeal (ambientLocal p.1) :=
  IsLocalization.AtPrime.map_eq_maximalIdeal _ _

lemma equations_le : localEquations p ≤ maximalIdeal (ambientLocal p.1) := by
  rw [← ambient_max p]
  exact Ideal.map_mono p.2.property

lemma comparison_max :
    (maximalIdeal (ambientLocal p.1)).map (ambientComparison p.1) =
    RingHom.ker (germValue 0) := by
  rw [← ambient_max p,Ideal.map_map]
  refine (congrArg (Ideal.map ((ambientComparison p.1).comp (algebraMap _ (ambientLocal p.1)))) (ker_point p)).trans ?_
  rw [Ideal.map_span,← Set.range_comp,germCoordinates]
  congr 2
  funext i
  simp only [Function.comp_apply,RingHom.comp_apply,ambient_polynomial p,
    polynomialGerm,AlgebraicSpec.polynomialGerm,map_sub,eval₂Hom_X',eval₂Hom_C,
    add_sub_cancel_left]

def baseMap : affinePolynomials m →+* ambientLocal p.1 :=
  eval₂Hom ((algebraMap (affinePolynomials n) (ambientLocal p.1)).comp C)
    fun j => algebraMap _ (ambientLocal p.1)
      (X (e.symm (.inl j)) - C (p.1 (e.symm (.inl j))))

lemma base_le : (idealOfVars (Fin m) ℂ).map (baseMap p e) ≤ maximalIdeal (ambientLocal p.1) := by
  rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,baseMap,eval₂Hom_X',← ambient_max p]
  apply Ideal.mem_map_of_mem
  rw [RingHom.mem_ker,pointValue_eq_eval]
  simp

set_option maxHeartbeats 600000 in
lemma generate
    (he : localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)))
    (hz : system p e g 0 = 0)
    (hj : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) :
    maximalIdeal (ambientLocal p.1) =
      (idealOfVars (Fin m) ℂ).map (baseMap p e) ⊔ localEquations p := by
  let M := maximalIdeal (ambientLocal p.1)
  let A := algebraMap (affinePolynomials n) (ambientLocal p.1)
  let B := (idealOfVars (Fin m) ℂ).map (baseMap p e)
  let J := (B ⊔ localEquations p) ⊔ M * M
  let q := Ideal.Quotient.mk J
  let ρ := q.comp A
  let := RingHom.toAlgebra (R := ℂ) (S := ambientLocal p.1 ⧸ J) (ρ.comp C)
  have hc : ∀ c, ρ (C c) = algebraMap ℂ _ c := fun _ => rfl
  have hs (P : affinePolynomials n) : A P - A (C (eval p.1 P)) ∈ M := by
    rw [← map_sub]
    unfold M
    rw [← ambient_max p]
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker,pointValue_eq_eval]
    simp
  have sq (P Q : affinePolynomials n) : (ρ P - ρ (C (eval p.1 P))) *
      (ρ Q - ρ (C (eval p.1 Q))) = 0 := by
    simp only [ρ,RingHom.comp_apply,← map_sub q,← map_mul q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show M*M ≤ J from le_sup_right)
    exact Ideal.mul_mem_mul (hs P) (hs Q)
  have hx (j : Fin m) : ρ (X (e.symm (.inl j))) = ρ (C (p.1 (e.symm (.inl j)))) := by
    apply Ideal.Quotient.eq.mpr
    apply (show B ≤ J from le_sup_left.trans le_sup_left)
    have t : baseMap p e (X j) ∈ B := Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _))
    rw [baseMap,eval₂Hom_X',map_sub] at t
    exact t
  have hg (j : Fin k) : ρ (g j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show localEquations p ≤ J from le_sup_right.trans le_sup_left)
    rw [he]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
  have E : ρ = (ρ.comp C).comp (eval p.1) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [RingHom.comp_apply,eval_X]
      exact sub_eq_zero.mp (tangent_zero (S := ambientLocal p.1 ⧸ J) p e g ρ hc sq hx hg hz hj i)
  refine le_antisymm ?_ (sup_le (base_le p e) (equations_le p))
  have fg : M.FG := by
    unfold M
    rw [← ambient_max p]
    rw [congrArg (Ideal.map A) (ker_point p),Ideal.map_span]
    exact Submodule.fg_span ((Set.finite_range _).image _)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot fg (maximalIdeal_le_jacobson ⊥)
  change M ≤ J
  unfold M
  rw [← ambient_max p,Ideal.map_le_iff_le_comap]
  intro P h
  rw [RingHom.mem_ker,pointValue_eq_eval] at h
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  change ρ P = 0
  rw [E,RingHom.comp_apply,h,map_zero]

lemma mapMax {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (h : I ≤ maximalIdeal R) :
    ((maximalIdeal R).map (Ideal.Quotient.mk I)).IsMaximal := by
  have : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top h
  let := Ideal.Quotient.nontrivial_iff.mpr this
  let := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  infer_instance

lemma params_eq : params p e = (Ideal.Quotient.mk (localEquations p)).comp (baseMap p e) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [params,eval₂Hom_C,RingHom.comp_apply,baseMap]
    rfl
  · intro i
    simp only [params,eval₂Hom_X',RingHom.comp_apply,baseMap]
    rfl

lemma map_max : (algIdeal p).map (localComparison p) = anIdeal p := by
  unfold algIdeal anIdeal
  rw [← comparison_max p, Ideal.map_map,Ideal.map_map]
  rfl


lemma alg_residue (a : algebraicLocal p) :
    ∃ P, a - params p e P ∈ algIdeal p := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨⟨r,s⟩,h⟩ := IsLocalization.surj (RingHom.ker (pointValue p.1)).primeCompl b
  let c := pointValue p.1 r / pointValue p.1 s
  refine ⟨C c,?_⟩
  rw [params_eq,RingHom.comp_apply,baseMap,eval₂Hom_C,RingHom.comp_apply,← map_sub]
  apply Ideal.mem_map_of_mem
  let A := algebraMap (affinePolynomials n) (ambientLocal p.1)
  have U := IsLocalization.map_units (ambientLocal p.1) s
  have H : (b - A (C c)) * A s ∈ maximalIdeal (ambientLocal p.1) := by
    change b * A s = A r at h
    rw [sub_mul,h,← map_mul,← map_sub,← ambient_max p]
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker,map_sub,map_mul,show pointValue p.1 (C c) = c by
      rw [pointValue_eq_eval,eval_C],div_mul_cancel₀ _ (show pointValue p.1 s ≠ 0 from s.property),sub_self]
  exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem H).resolve_right
    (show A s ∉ maximalIdeal (ambientLocal p.1) from fun h => h U)

lemma an_residue (a : analyticLocal p) :
    ∃ P, a - localComparison p (params p e P) ∈ anIdeal p := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨C (germValue 0 b),?_⟩
  simp only [params,eval₂Hom_C,localComparison,AlgebraicSpec.localComparison,
    AlgebraicSpec.algebraicConstants,RingHom.comp_apply,Ideal.Quotient.lift_mk]
  rw [ambient_polynomial p,← map_sub]
  apply Ideal.mem_map_of_mem
  rw [RingHom.mem_ker,map_sub,sub_eq_zero]
  simp only [polynomialGerm,AlgebraicSpec.polynomialGerm,eval₂Hom_C]
  rfl

end Parameters

open Parameters MvPolynomial IsLocalRing

set_option maxHeartbeats 800000 in
theorem formalParameters : ParameterSpec.formalParameters := by
  intro n m k p e g he hz hj
  have h := implicitCoordinates p e g hz hj
  obtain ⟨G,hG,hc,hx⟩ := graphMap p e g he h
  have gen : (idealOfVars (Fin m) ℂ).map (params p e) = algIdeal p := by
    unfold algIdeal
    rw [generate p e g he hz hj,Ideal.map_sup,Ideal.map_quotient_self,sup_bot_eq,
      params_eq,Ideal.map_map]
  have anGen : (idealOfVars (Fin m) ℂ).map ((localComparison p).comp (params p e)) =
      anIdeal p := by
    rw [← Ideal.map_map,gen,map_max]
  refine ⟨h,mapMax _ (equations_le p),?_,?_,?_⟩
  · unfold anIdeal
    rw [← germMaximal]
    apply mapMax
    rw [germMaximal,← comparison_max p]
    exact Ideal.map_mono (equations_le p)
  · apply jetEquiv (R := algebraicLocal p) _ _ gen (alg_residue p e)
      (G.comp (localComparison p)) _ hc hx
    rw [← Ideal.map_le_iff_le_comap,← Ideal.map_map,map_max]
    exact Ideal.map_le_iff_le_comap.mpr hG
  · exact jetEquiv (R := analyticLocal p) _ _ anGen (an_residue p e) G hG hc hx

end JointExpansions.AN19

namespace JointExpansions.AN19.Parameters
open AdicCompletion ParameterSpec

private lemma liftJets {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (E : ∀ n : ℕ, (R ⧸ I ^ n) ≃+* (S ⧸ J ^ n))
    (h : ∀ {a b : ℕ} (hab : a ≤ b) x, Ideal.Quotient.factorPow J hab (E b x) =
      E a (Ideal.Quotient.factorPow I hab x)) :
    ∃ F : AdicCompletion I R →+* AdicCompletion J S,
      ∀ n x, evalₐ J n (F x) = E n (evalₐ I n x) := by
  let f := fun n => (E n).toRingHom.comp (evalₐ I n).toRingHom
  have hf : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow J hab).comp (f b) = f a := by
    intro a b hab
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J hab (E b (evalₐ I b x)) = E a (evalₐ I a x)
    obtain ⟨r,rfl⟩ := AdicCompletion.mk_surjective I R x
    rw [h,evalₐ_mk,evalₐ_mk]
    exact congrArg (E a) (AdicCompletion.Ideal.mk_eq_mk I hab r)
  exact ⟨liftRingHom J f hf, evalₐ_liftRingHom J f hf⟩

/-- Pass the finite substitutions to the limit, retaining their values on every jet. -/
theorem completionOfJets {m : ℕ} {R : Type} [CommRing R]
    {I : Ideal R} {φ : affinePolynomials m →+* R} (h : jets I φ) :
    ∃ F : MvPowerSeries (Fin m) ℂ ≃+* AdicCompletion I R,
      ∀ (d : ℕ) (s : MvPowerSeries (Fin m) ℂ),
      evalₐ I d (F s) = Ideal.Quotient.mk _ (φ (MvPowerSeries.truncTotal d s)) := by
  choose E hE using h
  let J := MvPolynomial.idealOfVars (Fin m) ℂ
  have H : ∀ {a b : ℕ} (hab : a ≤ b) x, Ideal.Quotient.factorPow I hab (E b x) =
      E a (Ideal.Quotient.factorPow J hab x) := by
    intro a b hab x
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hE]
    exact (hE a P).symm
  obtain ⟨F,hF⟩ := liftJets J I E H
  obtain ⟨G,hG⟩ := liftJets I J (fun d => (E d).symm) (by
    intro a b hab x
    apply (E a).injective
    rw [← H]
    simp)
  let T := RingEquiv.ofRingHom F G (by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro d
    simp [hF,hG]) (by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro d
    simp [hF,hG])
  refine ⟨(MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) ℂ).toRingEquiv.trans T,?_⟩
  intro d s
  change evalₐ I d (F (MvPowerSeries.toAdicCompletion (Fin m) ℂ s)) = _
  rw [hF]
  exact hE d _

end JointExpansions.AN19.Parameters
