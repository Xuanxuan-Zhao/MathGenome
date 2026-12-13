import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DOP01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopDelta

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.DopDelta
open GeoVolumeTwo.Differential DOP01 DopParts Specs.GeoVolumeTwo.DopParts
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

lemma negative {X : Space} {U : X.left.Opens} {i : ℤ} {P : Op X U}
    (p : orderLE i P) (hi : i < 0) : P = 0 := by
  apply f0
  have h : (i+1).toNat = 0 := by omega
  exact h ▸ (show F (i+1).toNat P from p)

theorem structureGraded : Specs.GeoVolumeTwo.DopDelta.structureGraded := by
  intro X h
  constructor
  · intro x
    obtain ⟨U,hx,n,g,hg⟩ := (symbols X h).1 x
    obtain ⟨D,hd,_⟩ := (symbols X h).2 U n g (.inl hg)
    let := h.2.2.1
    let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    let : IsNoetherianRing Γ(X.left,U) :=
      IsLocallyNoetherian.component_noetherian (X := X.left) ⟨U,hg.1⟩
    exact ⟨U,hx,n,_,(hd.2 U le_rfl).2,inferInstance⟩
  intro U
  refine ⟨?_,by simp [structureStep],fun t ht => ite_eq_left ht,?_,?_,topMult,?_⟩
  · intro i j hij
    unfold structureStep
    split_ifs <;> first | omega | exact le_rfl | exact bot_le
  · intro t ht
    unfold structureStep
    split_ifs <;> first | rfl | omega
  · intro i s
    by_cases hi : i < 0
    · simp only [structureStep,ite_eq_left hi,Submodule.mem_bot]
      constructor
      · rintro rfl
        exact ⟨0,fZero _,rfl⟩
      · rintro ⟨P,hp,rfl⟩
        rw [negative hp hi]
        rfl
    · refine ⟨fun _ => ⟨mult s, fMono (fMult s) (show 1 ≤ (i+1).toNat by omega),
        (topMult s 1).trans (mul_one s)⟩,fun _ => by simp [structureStep,hi]⟩
  · intro i j P hp s hs
    by_cases hi : i < 0
    · rw [negative hp hi]
      exact ⟨Submodule.zero_mem _,fun _ => Submodule.zero_mem _⟩
    by_cases hj : j < 0
    · simp [structureStep,hj] at hs
      simp [hs]
    simp [structureStep,show ¬ i+j < 0 by omega]
    intro hpos
    split <;> first | omega | exact Submodule.mem_top

open MvPolynomial

def wave (n : ℕ) : Words n →ₐ[ℂ] Module.End ℂ (Poly n) :=
  FreeAlgebra.lift ℂ (Sum.elim (fun i => -(pd i).toLinearMap)
    (fun i => LinearMap.mul ℂ _ (Xp i)))

lemma waveRel {a b : Words n} (h : WeylRel n a b) : wave n a = wave n b := by
  cases h with
  | xx i j =>
    simp only [map_mul,Xgen,wave,FreeAlgebra.lift_ι_apply,Sum.elim_inl]
    refine LinearMap.ext fun z => ?_
    simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]
    exact LinearMap.congr_fun (pdComm i j).eq z
  | dd i j =>
    simp only [map_mul,Dgen,wave,FreeAlgebra.lift_ι_apply,Sum.elim_inr]
    exact LinearMap.ext fun z => mul_left_comm _ _ _
  | dx i j =>
    rw [map_sub,map_mul,map_mul,apply_ite (wave n),map_one,map_zero]
    simp only [Dgen,Xgen,wave,FreeAlgebra.lift_ι_apply,Sum.elim_inr,Sum.elim_inl]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_sub_neg]
    change pd j (Xp i * z) - Xp i * pd j z = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,pdSpec n j i]
    by_cases h : i = j
    · simp [h]
    · simp [h,Ne.symm h]

def fourier (n : ℕ) : Weyl n →ₐ[ℂ] Module.End ℂ (Poly n) :=
  RingQuot.liftAlgHom ℂ ⟨wave n,fun _ _ => waveRel⟩

lemma fourierX (i : Fin n) : fourier n (coord i) = -(pd i).toLinearMap := by
  rw [fourier,coord,letter,RingQuot.liftAlgHom_mkAlgHom_apply,wave,FreeAlgebra.lift_ι_apply]
  rfl
lemma fourierD (i : Fin n) : fourier n (deriv i) = LinearMap.mul ℂ _ (Xp i) := by
  rw [fourier,deriv,letter,RingQuot.liftAlgHom_mkAlgHom_apply,wave,FreeAlgebra.lift_ι_apply]
  rfl

def atOne (n : ℕ) : Weyl n →ₗ[ℂ] Poly n :=
  (LinearMap.applyₗ (1 : Poly n)).comp (fourier n).toLinearMap

lemma killsIdeal (n : ℕ) : (deltaIdeal n).restrictScalars ℂ ≤ LinearMap.ker (atOne n) := by
  intro P hp
  change P ∈ Submodule.span (Weyl n) (Set.range coord) at hp
  change fourier n P 1 = 0
  induction hp using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; rw [fourierX]; simp [pd]
  | zero => simp
  | add _ _ _ _ h k => simp [h,k]
  | smul c x _ h => rw [smul_eq_mul,map_mul,Module.End.mul_apply,h,map_zero]

def evDelta (n : ℕ) : Delta n →ₗ[ℂ] Poly n :=
  ((deltaIdeal n).restrictScalars ℂ).liftQ (atOne n) (killsIdeal n)

lemma evAct (P : Weyl n) (s : Delta n) :
    evDelta n (P • s) = fourier n P (evDelta n s) := by
  obtain ⟨Q,rfl⟩ := (deltaIdeal n).mkQ_surjective s
  rw [← map_smul]
  change fourier n (P * Q) 1 = fourier n P (fourier n Q 1)
  rw [map_mul]; rfl

lemma evOne (n : ℕ) : evDelta n (vacuum n) = 1 := by
  change fourier n 1 1 = 1
  rw [map_one (fourier n)]; rfl

lemma polyInc (a : Fin n → ℕ) (i : Fin n) :
    polyBasis n (inc a i) = Xp i * polyBasis n a := by
  simp only [polyFormula,inc,pow_add,Finset.prod_mul_distrib,pow_ite,pow_one,pow_zero,
    Finset.prod_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [mul_comm]

lemma evPowerD (a : Fin n → ℕ) :
    evDelta n (powerWord deriv a • vacuum n) = polyBasis n a := by
  induction a using exp_ind with
  | hz => simp [powerZero,evOne,polyFormula]
  | hs a i ih => rw [powerInc dd,mul_smul,evAct,ih,fourierD,polyInc]; rfl

def back (n : ℕ) : Poly n →ₗ[ℂ] Delta n :=
  (polyBasis n).constr ℂ (fun a => powerWord deriv a • vacuum n)

lemma backBasis (a : Fin n → ℕ) :
    back n (polyBasis n a) = powerWord deriv a • vacuum n :=
  Module.Basis.constr_basis ..

lemma sectionEv (p : Poly n) : evDelta n (back n p) = p := by
  have e : (evDelta n).comp (back n) = LinearMap.id := by
    apply (polyBasis n).ext
    intro a
    rw [LinearMap.comp_apply,backBasis,evPowerD]; rfl
  exact LinearMap.congr_fun e p

lemma backOne (n : ℕ) : back n 1 = vacuum n := by
  simpa [polyFormula,powerZero] using backBasis (n := n) 0

lemma backD (i : Fin n) (p : Poly n) :
    back n (Xp i * p) = deriv i • back n p := by
  have h : (back n).comp (LinearMap.mul ℂ _ (Xp i)) =
      (Algebra.lsmul ℂ ℂ (Delta n) (deriv i)).comp (back n) := by
    apply (polyBasis n).ext
    intro a
    change back n (Xp i * polyBasis n a) = deriv i • back n (polyBasis n a)
    rw [← polyInc,backBasis,backBasis,powerInc dd,mul_smul]
  exact LinearMap.congr_fun h p

lemma killVac (i : Fin n) : coord i • vacuum n = 0 := by
  rw [vacuum,← map_smul,smul_eq_mul,mul_one,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨_,rfl⟩

lemma backX (i : Fin n) (p : Poly n) :
    back n (-(pd i p)) = coord i • back n p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = c • (1 : Poly n) by rw [← C_mul',mul_one],
      Derivation.map_smul,map_smul,backOne,smul_comm (coord i) c,killVac]
    simp [pd]; exact (smul_zero (A := Delta n) c).symm
  | add a b ha hb => rw [map_add,neg_add,map_add,ha,hb,map_add,smul_add]
  | mul_X p j ih =>
    change back n (-pd i (p * Xp j)) = coord i • back n (p * Xp j)
    rw [mul_comm p,Derivation.leibniz,smul_eq_mul,smul_eq_mul,neg_add,← mul_neg,
      map_add,backD,ih,backD,← mul_smul,dx,add_smul,mul_smul,pdSpec n i j]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]

lemma retraction (s : Delta n) : back n (evDelta n s) = s := by
  obtain ⟨P,rfl⟩ := (deltaIdeal n).mkQ_surjective s
  have H : ∀ v : Delta n, back n (evDelta n v) = v →
      back n (evDelta n (P • v)) = P • v := by
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel n) P
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      intro v hv
      rw [AlgHom.commutes,algebraMap_smul,map_smul,map_smul,hv]
    | grade1 a =>
      intro v hv
      cases a with
      | inl i =>
        change back n (evDelta n (coord i • v)) = coord i • v
        rw [evAct,fourierX]
        exact (backX i _).trans (congrArg (coord i • ·) hv)
      | inr i =>
        change back n (evDelta n (deriv i • v)) = deriv i • v
        rw [evAct,fourierD]
        exact (backD i _).trans (congrArg (deriv i • ·) hv)
    | mul a b ha hb => intro v hv; rw [map_mul,mul_smul]; exact ha _ (hb v hv)
    | add a b ha hb => intro v hv; rw [map_add,add_smul,map_add,map_add,ha v hv,hb v hv]
  have h := H (vacuum n) (by rw [evOne,backOne])
  rwa [vacuum,← map_smul,smul_eq_mul,mul_one] at h

def identify (n : ℕ) : Delta n ≃ₗ[ℂ] Poly n :=
  { evDelta n with invFun := back n
                   left_inv := retraction
                   right_inv := sectionEv }

def filtrationD (n : ℕ) (t : ℤ) : Submodule ℂ (Delta n) where
  carrier := {s | bounded t (evDelta n s)}
  zero_mem' := by intro a _; simp
  add_mem' := by
    intro s u hs hu a ha
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hs a ha,hu a ha,add_zero]
  smul_mem' := by
    intro c s hs a ha
    rw [map_smul,coeff_smul,hs a ha,smul_zero]

lemma increasing (n : ℕ) : Monotone (filtrationD n) :=
  fun _ _ h _ hs a ha => hs a (lt_of_le_of_lt h ha)

def wt (a : Fin n →₀ ℕ) : ℤ := ∑ i, (a i : ℤ)
lemma wtAdd (a : Fin n →₀ ℕ) (i : Fin n) :
    wt (a + Finsupp.single i 1) = wt a + 1 := by
  simp [wt,Finset.sum_add_distrib,Finsupp.single_apply]

lemma lowerX (i : Fin n) (t : ℤ) (s : Delta n) (hs : s ∈ filtrationD n t) :
    coord i • s ∈ filtrationD n (t-1) := by
  intro a ha
  change t-1 < wt a at ha
  rw [evAct,fourierX,LinearMap.neg_apply,coeff_neg]
  change -(pderiv i (evDelta n s)).coeff a = 0
  rw [coeff_pderiv,hs _ (show t < wt (a + Finsupp.single i 1) by rw [wtAdd]; omega)]
  simp

lemma raiseD (i : Fin n) (t : ℤ) (s : Delta n) (hs : s ∈ filtrationD n t) :
    deriv i • s ∈ filtrationD n (t+1) := by
  intro a ha
  change t+1 < wt a at ha
  rw [evAct,fourierD]
  change (MvPolynomial.X i * evDelta n s).coeff a = 0
  rw [coeff_X_mul']
  split
  · rename_i hi
    apply hs
    have h : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have e := wtAdd (a - Finsupp.single i 1) i
    rw [tsub_add_cancel_of_le h] at e
    change t < wt _
    omega
  · rfl

lemma vacMem (n : ℕ) : vacuum n ∈ filtrationD n 0 := by
  intro a ha
  rw [evOne,coeff_one]
  split
  · subst a; simp at ha
  · rfl

lemma exhausted (s : Delta n) : ∃ m : ℕ, s ∈ filtrationD n m := by
  classical
  refine ⟨(evDelta n s).support.sup (fun a => ∑ i, a i),?_⟩
  intro a ha
  by_contra hn
  have h := Finset.le_sup (f := fun a : Fin n →₀ ℕ => ∑ i, a i) (mem_support_iff.mpr hn)
  exact (not_le_of_gt ha) (by exact_mod_cast h)

lemma bottom (n : ℕ) : filtrationD n (-1) = ⊥ := by
  apply le_bot_iff.mp
  intro s hs
  rw [Submodule.mem_bot]
  apply (identify n).injective
  rw [map_zero]
  exact MvPolynomial.eq_zero_iff.mpr fun a => hs a (by
    have : 0 ≤ ∑ i, (a i : ℤ) := by positivity
    omega)

lemma wordAct (l : List (Letter n)) (j : ℤ) (s : Delta n) (hs : s ∈ filtrationD n j) :
    (l.map letter).prod • s ∈ filtrationD n ((l.map (degree .order)).sum + j) := by
  induction l with
  | nil => simpa
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,mul_smul,List.sum_cons,add_assoc]
    cases a with
    | inl i =>
      change coord i • _ ∈ filtrationD n (0 + _)
      exact increasing n (by omega) (lowerX i _ _ ih)
    | inr i =>
      change deriv i • _ ∈ filtrationD n (1 + _)
      rw [add_comm 1]
      exact raiseD i _ _ ih

lemma compatibleD (i j : ℤ) (P : Weyl n) (hp : P ∈ weylStep n .order i)
    (s : Delta n) (hs : s ∈ filtrationD n j) : P • s ∈ filtrationD n (i+j) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    exact increasing n (add_le_add_left hl _) (wordAct l j s hs)
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha

lemma derivativeWord (a : Fin n → ℕ) :
    ∃ l : List (Letter n), (l.map (degree .order)).sum = ∑ i, (a i : ℤ) ∧
      powerWord deriv a = (l.map letter).prod := by
  induction a using exp_ind with
  | hz => exact ⟨[],by simp,by simp [powerZero]⟩
  | hs a i ih =>
    obtain ⟨l,hl,hp⟩ := ih
    refine ⟨Sum.inr i :: l,?_,?_⟩
    · simp [hl,degree,inc,Finset.sum_add_distrib,add_comm]
    · rw [List.map_cons,List.prod_cons,powerInc dd,hp]; rfl

lemma polyMono (a : Fin n →₀ ℕ) :
    monomial a (1 : ℂ) = polyBasis n (fun i => a i) := by
  rw [polyBasis,Module.Basis.reindex_apply,coe_basisMonomials]
  change _ = monomial (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite a)) _
  rw [Equiv.symm_apply_apply]

lemma generated (t : ℤ) (s : Delta n) : s ∈ filtrationD n t ↔
    ∃ P ∈ weylStep n .order t, P • vacuum n = s := by
  constructor
  · intro hs
    let L := (deltaIdeal n).mkQ.restrictScalars ℂ
    suffices s ∈ (weylStep n .order t).map L by
      obtain ⟨P,hp,rfl⟩ := this
      exact ⟨P,hp,by rw [vacuum,← map_smul,smul_eq_mul,mul_one]; rfl⟩
    rw [← retraction s, as_sum (evDelta n s),map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hw : wt a ≤ t := le_of_not_gt fun h => (mem_support_iff.mp ha) (hs a h)
    have he : monomial a ((evDelta n s).coeff a) =
        (evDelta n s).coeff a • monomial a (1 : ℂ) := by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [he,map_smul,polyMono,backBasis]
    apply Submodule.smul_mem
    obtain ⟨l,hl,hp⟩ := derivativeWord (fun i => a i)
    refine ⟨_,Submodule.subset_span ⟨l,hl.le.trans hw,hp⟩,?_⟩
    rw [vacuum,← map_smul,smul_eq_mul,mul_one]; rfl
  · rintro ⟨P,hp,rfl⟩
    simpa only [add_zero] using compatibleD _ _ _ hp _ (vacMem n)

lemma goodD (n : ℕ) : WeylGood n .order (Delta n) (filtrationD n) := by
  refine ⟨increasing n,fun s => ?_,⟨-1,bottom n⟩,compatibleD,1,fun _ => 0,
    fun _ => vacuum n,fun _ => vacMem n,?_⟩
  · obtain ⟨m,hm⟩ := exhausted s
    exact ⟨m,hm⟩
  · intro t s hs
    obtain ⟨P,hp,rfl⟩ := (generated _ _).mp hs
    exact ⟨fun _ => P,fun _ => by simpa,by simp⟩

lemma constant_of_killed (s : Delta n) (h : ∀ i : Fin n, coord i • s = 0) :
    s = (evDelta n s).coeff 0 • vacuum n := by
  apply (identify n).injective
  change evDelta n s = evDelta n _
  rw [map_smul,evOne,← C_mul',mul_one]
  apply MvPolynomial.ext
  intro a
  by_cases ha : a = 0
  · simp [ha]
  rw [coeff_C_of_ne_zero ha]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h0
    exact ha (Finsupp.ext h0)
  let b := a - Finsupp.single i 1
  have hab : b + Finsupp.single i 1 = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hd : pderiv i (evDelta n s) = 0 := by
    have he := congrArg (evDelta n) (h i)
    rw [evAct,fourierX,LinearMap.neg_apply,map_zero,neg_eq_zero] at he
    exact he
  have hc := coeff_pderiv (i := i) (evDelta n s) b
  rw [hd,hab] at hc
  have hn : (b i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b i)
  exact (mul_eq_zero.mp (hc.symm.trans (by simp))).resolve_right hn

lemma simpleD (S : Submodule (Weyl n) (Delta n)) (s : Delta n)
    (hs : s ∈ S) (hne : s ≠ 0) : S = ⊤ := by
  obtain ⟨m,hm⟩ := exhausted s
  suffices vacuum n ∈ S by
    apply top_unique
    intro u _
    obtain ⟨k,hk⟩ := exhausted u
    obtain ⟨P,_,rfl⟩ := (generated _ _).mp hk
    exact S.smul_mem P this
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases h : ∀ i : Fin n, coord i • s = 0
    · have he := constant_of_killed s h
      let c := (evDelta n s).coeff 0
      have hc : c ≠ 0 := by
        intro h0
        apply hne
        rw [he,show (evDelta n s).coeff 0 = 0 from h0]
        exact zero_smul ℂ (vacuum n)
      have e : c⁻¹ • s = vacuum n := by
        conv => lhs; rhs; rw [he]
        exact inv_smul_smul₀ hc (vacuum n)
      rw [← e]
      exact (S.restrictScalars ℂ).smul_mem _ hs
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hl := lowerX i _ _ hm
    cases m with
    | zero =>
      rw [Nat.cast_zero,zero_sub,bottom,Submodule.mem_bot] at hl
      exact (hi hl).elim
    | succ m =>
      rw [Nat.cast_succ,add_sub_cancel_right] at hl
      exact ih m (Nat.lt_succ_self _) _ (S.smul_mem _ hs) hi hl

lemma presented (n : ℕ) : Module.FinitePresentation (Weyl n) (Delta n) := by
  apply Module.finitePresentation_of_surjective (deltaIdeal n).mkQ (deltaIdeal n).mkQ_surjective
  rw [Submodule.ker_mkQ]
  exact Submodule.fg_span (Set.finite_range _)

lemma coherentD (r : ℕ) (f : (Fin r → Weyl n) →ₗ[Weyl n] Delta n) :
    (LinearMap.ker f).FG := by
  let := presented n
  by_cases h : ∀ v, f v = 0
  · rw [show f = 0 from LinearMap.ext h,LinearMap.ker_zero]
    exact Module.Finite.fg_top
  push Not at h
  obtain ⟨v,hv⟩ := h
  exact Module.FinitePresentation.fg_ker f (LinearMap.range_eq_top.mp
    (simpleD _ (f v) ⟨v,rfl⟩ hv))

theorem deltaGraded : Specs.GeoVolumeTwo.DopDelta.deltaGraded := by
  intro n
  refine ⟨presented n,coherentD,identify n,filtrationD n,evOne n,fun a => ?_,
    goodD n,fun _ _ => Iff.rfl,generated,?_,lowerX,?_⟩
  · exact (evPowerD a).trans (polyFormula a)
  · intro i s
    change evDelta n _ = _
    rw [evAct,fourierX]; rfl
  · intro i s
    change evDelta n _ = _
    rw [evAct,fourierD]; rfl

lemma augmentationKernel {A : Type} [CommRing A] [IsNoetherianRing A]
    (n r : ℕ) (v : Fin r → A) :
    ∃ K : Submodule (MvPolynomial (Fin n) A) (Fin r → MvPolynomial (Fin n) A),
      K.FG ∧ ∀ a, a ∈ K ↔ ∑ i, (a i).constantCoeff * v i = 0 := by
  let K : Submodule (MvPolynomial (Fin n) A) (Fin r → MvPolynomial (Fin n) A) :=
    { carrier := {a | ∑ i, (a i).constantCoeff * v i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib] at *
        rw [ha,hb,zero_add]
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,
          ← Finset.mul_sum] at *
        rw [ha,mul_zero] }
  exact ⟨K,IsNoetherian.noetherian _,fun _ => Iff.rfl⟩

theorem structureCoherence : Specs.GeoVolumeTwo.DopDelta.structureCoherence := by
  intro X h U
  refine ⟨fun _ => asMult,?_,?_⟩
  · intro V k t s hs
    by_cases ht : t < 0
    · simp [structureStep,ht] at hs
      simp [hs]
    · simp [structureStep,ht]
  · intro m g hg
    obtain ⟨D,hd,_⟩ := (symbols X h).2 U m g (.inl hg)
    let := h.2.2.1
    let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    let : IsNoetherianRing Γ(X.left,U) :=
      IsLocallyNoetherian.component_noetherian (X := X.left) ⟨U,hg.1⟩
    exact ⟨⟨D,hd.1,(hd.2 U le_rfl).2⟩,fun x => ⟨C x,constantCoeff_C _ _⟩,
      constantCoeff_X _,augmentationKernel m⟩

end GeoVolumeTwo.DopDelta
