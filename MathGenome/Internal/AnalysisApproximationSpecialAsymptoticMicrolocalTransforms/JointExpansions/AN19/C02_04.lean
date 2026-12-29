import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff InnerProductSpace
namespace JointExpansions.AN19.Commutator
open Bookkeeping CompactComposition C01_02
variable {n : ℕ} {U : Set (E n)} {a b : Sym n} {m l : ℝ}
open private addBd negBd zeroBd congrBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

lemma subSym (ha : IsSymbol U m a) (hb : IsSymbol U m b) : IsSymbol U m (a-b) := by
  refine ⟨ha.1, ha.2.1.sub hb.2.1, ?_⟩
  intro K hK hc α β
  let N := degree α + degree β
  obtain ⟨A,hA,f⟩ := finite_bounds (ha.2.2 K hK hc) N
  obtain ⟨B,hB,g⟩ := finite_bounds (hb.2.2 K hK hc) N
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x hx ξ
  rw [sub_eq_add_neg]
  exact addBd (ha.1.prod isOpen_univ) (show (x,ξ) ∈ U ×ˢ Set.univ from ⟨hK hx,trivial⟩)
    ha.2.1 hb.2.1.neg (f x hx ξ) (negBd (g x hx ξ)) α β le_rfl

lemma sumSym {ι : Type} (s : Finset ι) (ho : IsOpen U) (f : ι → Sym n)
    (hf : ∀ i, IsSymbol U m (f i)) : IsSymbol U m (∑ i ∈ s, f i) := by
  classical
  have h0 : IsSymbol U m (0 : Sym n) := by
    refine ⟨ho,contDiffOn_const,?_⟩
    intro K hK hc α β
    exact ⟨0,le_rfl,fun x _ ξ => zeroBd (N := degree α + degree β) α β le_rfl⟩
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← sub_neg_eq_add, ← zero_sub (∑ j ∈ s, f j)]
    exact subSym (hf i) (subSym h0 ih)

def crossTerm (a b : Sym n) : Sym n :=
  ∑ i : Fin n, part (.inr i) a * part (.inl i) b

lemma ham_eq (a b : Sym n) : hamilton a b = crossTerm a b - crossTerm b a := by
  funext z
  simp only [hamilton,crossTerm,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,part_eq,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (fderiv ℝ b z _)]
  rfl

lemma crossSym (ha : IsSymbol U m a) (hb : IsSymbol U l b) :
    IsSymbol U (m+l-1) (crossTerm a b) := by
  apply sumSym _ ha.1
  intro i
  have h := (symbol_rules ((symbol_rules ha).1 0 (unitMI i))).2.1
    ((symbol_rules hb).1 (unitMI i) 0)
  rw [show m - degree (unitMI i) + (l - degree (0 : MI n)) = m+l-1 by
    simp [unitMI, degree, Pi.single_apply]; ring] at h
  exact h

lemma hamSym (ha : IsSymbol U m a) (hb : IsSymbol U l b) :
    IsSymbol U (m+l-1) (hamilton a b) := by
  rw [ham_eq]
  exact subSym (crossSym ha hb) (by rw [add_comm m]; exact crossSym hb ha)

lemma localSym {c : Sym n} (ha : IsSymbol U m a)
    (h : Set.EqOn a c (U ×ˢ Set.univ)) : IsSymbol U m c := by
  refine ⟨ha.1, ha.2.1.congr h.symm, ?_⟩
  intro K hK hc α β
  obtain ⟨A,hA,f⟩ := finite_bounds (ha.2.2 K hK hc) (degree α + degree β)
  refine ⟨A,hA,?_⟩
  intro x hx ξ
  exact congrBd (f x hx ξ) (h.eventuallyEq_of_mem ((ha.1.prod isOpen_univ).mem_nhds
    (show (x,ξ) ∈ U ×ˢ Set.univ from ⟨hK hx,trivial⟩))) α β le_rfl

lemma symDiff (ha : IsSymbol U m a) {z : Phase n} (hz : z ∈ U ×ˢ Set.univ) :
    DifferentiableAt ℝ a z :=
  (ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds hz)).differentiableAt (by simp)

theorem representatives_conditional : Expected.representatives := by
  intro n U m l a b p q ha hb hp hq
  refine ⟨hamSym hp.1 hq.1,?_⟩
  have h := hamSym hp.2 hb
  have k := hamSym hq.2 hp.1
  rw [show m-1+l-1 = m+l-1-1 by ring] at h
  rw [show l-1+m-1 = m+l-1-1 by ring] at k
  apply localSym (subSym h k)
  intro z hz
  simp only [Pi.sub_apply,hamilton, fderiv_sub (symDiff ha hz) (symDiff hp.1 hz),
    fderiv_sub (symDiff hb hz) (symDiff hq.1 hz), sub_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def omegaForm (u v : Phase n) := tautological u v - tautological v u

/-- Differentiate the pullback identity in two directions. The Hessian terms cancel by symmetry. -/
lemma symplectic {T : Phase n → Phase n} {z : Phase n}
    (ht : ContDiffAt ℝ 2 T z)
    (he : ∀ᶠ w in 𝓝 z, ∀ v, tautological (T w) (fderiv ℝ T w v) = tautological w v)
    (u v : Phase n) :
    omegaForm (fderiv ℝ T z u) (fderiv ℝ T z v) = omegaForm u v := by
  have dt := (ht.differentiableAt (by decide)).hasFDerivAt
  have dd := ((ht.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have aux (x y : Phase n) :
      tautological (T z) (fderiv ℝ (fderiv ℝ T) z x y) +
        tautological (fderiv ℝ T z x) (fderiv ℝ T z y) = tautological x y := by
    have h := dt.snd.inner ℝ (dd.clm_apply (hasFDerivAt_const y z)).fst
    have k := (hasFDerivAt_id (𝕜 := ℝ) z).snd.inner ℝ (hasFDerivAt_const y.1 z)
    have e := h.unique (k.congr_of_eventuallyEq (he.mono fun w hw => hw y))
    have ee := DFunLike.congr_fun e x
    simpa [tautological] using ee
  have a := aux u v
  rw [ht.isSymmSndFDerivAt (by simp) u v] at a
  unfold omegaForm
  linarith [aux v u]

lemma omega_ext {v w : Phase n} (h : ∀ u, omegaForm u v = omegaForm u w) : v = w := by
  apply Prod.ext
  · apply ext_inner_left ℝ
    intro x
    simpa [omegaForm,tautological] using h (0,x)
  · apply ext_inner_right ℝ
    intro x
    simpa [omegaForm,tautological] using h (x,0)

def fieldVec (f : Phase n →L[ℝ] ℝ) : Phase n :=
  (WithLp.toLp 2 (fun i => f (Y i)), WithLp.toLp 2 (fun i => -f (X i)))

lemma axes (v : Phase n) : (∑ i, v.1 i • X i) + (∑ i, v.2 i • Y i) = v := by
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,X,Y]
  · exact axis_sum v.1
  · exact axis_sum v.2

lemma fieldPair (f : Phase n →L[ℝ] ℝ) (v : Phase n) : omegaForm v (fieldVec f) = f v := by
  conv => rhs; rw [← axes v, map_add]
  simp only [omegaForm,tautological,fieldVec,PiLp.inner_apply,Real.inner_apply,
    map_sum,map_smul,smul_eq_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma field_map (D : Phase n →L[ℝ] Phase n)
    (h : ∀ u v, omegaForm (D u) (D v) = omegaForm u v) (f : Phase n →L[ℝ] ℝ) :
    D (fieldVec (f.comp D)) = fieldVec f := by
  have hi : Function.Injective D := by
    intro x y e
    apply omega_ext
    intro u
    rw [← h, ← h u y,e]
  have hs : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hi
  apply omega_ext
  intro u
  obtain ⟨x,rfl⟩ := hs u
  rw [h,fieldPair,fieldPair]
  rfl

lemma fieldEval (f : Phase n →L[ℝ] ℝ) (g : Phase n →L[ℝ] ℂ) :
    g (fieldVec f) = ∑ i, (f (Y i) • g (X i) - f (X i) • g (Y i)) := by
  rw [← axes (fieldVec f),map_add,map_sum,map_sum,← Finset.sum_add_distrib]
  simp [fieldVec,sub_eq_add_neg]

lemma bracketEval (f g : Phase n →L[ℝ] ℂ) :
    (∑ i, (f (Y i) * g (X i) - f (X i) * g (Y i))) =
      g (fieldVec (Complex.reCLM.comp f)) + Complex.I * g (fieldVec (Complex.imCLM.comp f)) := by
  rw [fieldEval,fieldEval,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    Complex.real_smul]
  linear_combination -g (X i) * Complex.re_add_im (f (Y i)) +
    g (Y i) * Complex.re_add_im (f (X i))

theorem invariance_conditional : Expected.invariance := by
  intro n T z a b ht he ha hb
  have hd := ht.differentiableAt (by decide)
  unfold hamilton
  rw [fderiv_comp z ha hd,fderiv_comp z hb hd,bracketEval,bracketEval]
  have aux (r : ℂ →L[ℝ] ℝ) :
      (fderiv ℝ b (T z) |>.comp (fderiv ℝ T z))
        (fieldVec (r.comp ((fderiv ℝ a (T z)).comp (fderiv ℝ T z)))) =
      fderiv ℝ b (T z) (fieldVec (r.comp (fderiv ℝ a (T z)))) :=
    congrArg (fderiv ℝ b (T z)) (field_map _ (symplectic ht he) (r.comp (fderiv ℝ a (T z))))
  rw [aux,aux]

/-- The surviving indices after removing zero are precisely the coordinate unit vectors. -/
lemma expandTwo (a b : Sym n) (z : Phase n) :
    expansion a b 2 z = a z * b z + -Complex.I * crossTerm a b z := by
  have hz : (0 : MI n) ∈ indices n 2 := index_mem.mpr (by simp [degree])
  have hi : (indices n 2).erase 0 = Finset.univ.image (unitMI (n := n)) := by
    ext α
    rw [Finset.mem_erase,index_mem,Finset.mem_image]
    constructor
    · rintro ⟨hne,hl⟩
      have hp : degree α ≠ 0 := by
        intro e
        apply hne
        funext i
        have h : α i ≤ degree α := Finset.single_le_sum (f := α)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (e ▸ h)
      have h0 : degree (0 : MI n) = 0 := by simp [degree]
      obtain ⟨i,e,_⟩ := unit_pair α 0 (by omega)
      cases i with
      | inl j => exact ⟨j,Finset.mem_univ _,e.symm⟩
      | inr j => exact False.elim (hne e)
    · rintro ⟨i,_,rfl⟩
      exact ⟨fun h => by simpa [h,degree] using unitDeg i,by simp⟩
  have inj : Function.Injective (unitMI (n := n)) := by
    intro i j h
    by_contra he
    simpa [unitMI,Pi.single_apply,he,Ne.symm he] using congrFun h i
  unfold expansion
  rw [← Finset.add_sum_erase _ _ hz, hi, Finset.sum_image inj.injOn]
  congr 1
  · simp [degree,mix0]
  · rw [crossTerm,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (∏ j, ((unitMI i j).factorial : ℂ)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [unitMI,Pi.single_apply,apply_ite (fun x : ℕ => x.factorial)]
    rw [hp,unitDeg,pow_one,div_one,Pi.mul_apply]
    change _ = -Complex.I * (mixed 0 (unitMI i) a z * mixed (unitMI i) 0 b z)
    ring

lemma constSym (ho : IsOpen U) (c : ℂ) : IsSymbol U 0 (fun _ => c) := by
  refine ⟨ho,contDiffOn_const,?_⟩
  intro K hK hc α β
  by_cases h : α = 0 ∧ β = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨‖c‖,norm_nonneg _,by simp [mix0]⟩
  refine ⟨0,le_rfl,?_⟩
  intro x hx ξ
  have e : mixed α β (fun _ => c) (x,ξ) = 0 := by
    change partials _ _ _ = _
    suffices ∀ ds : List (Phase n), ds ≠ [] → partials ds (fun _ => c) (x,ξ) = 0 by
      apply this
      intro he
      have hh := congrArg List.length he
      simp [coords,List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hh
      exact h (by simpa [funext_iff] using hh)
    intro ds hd
    have aux (l : List (Phase n)) : ∃ d : ℂ, partials l (fun _ => c) = fun _ => d := by
      induction l with
      | nil => exact ⟨c,rfl⟩
      | cons v l ih =>
        obtain ⟨d,ed⟩ := ih
        refine ⟨0,?_⟩
        funext z
        change fderiv ℝ (partials l _) z v = 0
        rw [ed]; simp
    cases ds with
    | nil => contradiction
    | cons v l =>
      obtain ⟨d,ed⟩ := aux l
      change fderiv ℝ (partials l _) _ v = 0
      rw [ed]; simp
  simp [e]

open JointExpansions.AN19.Composition
lemma productDifference {V : Opens (E n)} {c d : Sym n}
    (ha : IsSymbol V m a) (hb : IsSymbol V l b)
    (hc : SymbolProduct V m l a b c) (hd : SymbolProduct V l m b a d) :
    IsSymbol V (m+l-1) (c-d) ∧ principal a b ∈ LeadingSymbol V (m+l-1) (c-d) := by
  have h := hc.2.1.2
  have k := hd.2.1.2
  rw [add_comm l,mul_comm b] at k
  have eq : c-d = (c-a*b)-(d-a*b) := by abel
  refine ⟨eq.symm ▸ subSym h k,?_,?_⟩
  · have hp := (symbol_rules (constSym ha.1 (-Complex.I))).2.1 (hamSym ha hb)
    rw [zero_add] at hp
    exact hp
  · have f := hc.1 2 (by decide)
    have g := hd.1 2 (by decide)
    rw [add_comm l] at g
    have e : c-d-principal a b = (c-expansion a b 2)-(d-expansion b a 2) := by
      funext z
      simp only [Pi.sub_apply,expandTwo,principal,ham_eq]
      ring
    rw [e,show m+l-1-1 = m+l-(↑(2 : ℕ) : ℝ) by push_cast; ring]
    exact subSym f g

open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open MeasureTheory
lemma localDifference {Ω V : Opens (E n)} {M N : Kernel Ω} {c d : Sym n} {s t r : ℝ}
    (hc : HasLocalLeftSymbol V s M c) (hd : HasLocalLeftSymbol V t N d)
    (h : IsSymbol V r (c-d)) : HasLocalLeftSymbol V r (M-N) (c-d) := by
  obtain ⟨A,⟨hV,eA⟩,sc,C,hC,k,hk,ek⟩ := hc
  obtain ⟨B,⟨_,eB⟩,sd,D,hD,j,hj,ej⟩ := hd
  refine ⟨A-B,⟨hV,fun φ => by rw [sub_apply,eA,eB,sub_apply]⟩,h,C-D,?_,?_⟩
  · exact AmplitudeReduction.kernel_sub (KernelLimit.leftAmplitude sc)
      (KernelLimit.leftAmplitude sd) hC hD
  · refine ⟨k-j,hk.sub hj,fun φ => ?_⟩
    rw [show A-B-(C-D) = (A-C)-(B-D) by abel,sub_apply,ek,ej]
    unfold kernelPairing
    rw [← integral_sub (tested hk φ) (tested hj φ)]
    simp only [Pi.sub_apply,sub_mul]

lemma localOrder {Ω V : Opens (E n)} {K : Kernel Ω} (ha : HasLocalLeftSymbol V m K a) :
    IsSymbol V m a := by
  obtain ⟨_,_,h,_⟩ := ha
  exact h

open C01_01
open private pointBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

lemma classicalSub (ha : ClassicalSymbol U m a) (hb : ClassicalSymbol U m b) :
    ClassicalSymbol U m (a-b) := by
  obtain ⟨χ,p,hp⟩ := ha
  obtain ⟨ψ,q,hq⟩ := hb
  have h := change_cutoff hq hp.2.1
  refine ⟨χ,p-q,subSym hp.1 h.1,hp.2.1,fun j =>
    ⟨?_,(hp.2.2.1 j).2.sub (h.2.2.1 j).2⟩,?_⟩
  · intro x hx ξ hξ r hr
    simp only [Pi.sub_apply,(hp.2.2.1 j).1 x hx ξ hξ r hr,
      (h.2.2.1 j).1 x hx ξ hξ r hr,smul_sub]
  intro N hN
  have e : remainderSym (a-b) χ (p-q) N = remainderSym a χ p N - remainderSym b χ q N := by
    funext z
    simp only [remainderSym,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [e]
  exact subSym (hp.2.2.2 N hN) (h.2.2.2 N hN)

lemma firstRemainder {χ : E n → ℂ} {p : ℕ → Sym n} (h : ClassicalExpansion U m a χ p) :
    IsSymbol U (m-1) (a - fun z => χ z.2 * p 0 z) := by
  have e : remainderSym a χ p 1 = a - fun z => χ z.2 * p 0 z := by funext z; simp [remainderSym]
  simpa [e] using h.2.2.2 1 one_pos

lemma firstHom {χ : E n → ℂ} {p : ℕ → Sym n} (h : ClassicalExpansion U m a χ p) :
    HomogeneousOn U m (p 0) := by simpa using (h.2.2.1 0).1

/-- A classical symbol that satisfies the next lower bound has zero first coefficient off the zero section. -/
lemma lowerClass (ha : ClassicalSymbol U m a) (hb : IsSymbol U (m-1) a) :
    ClassicalSymbol U (m-1) a := by
  obtain ⟨χ,p,h⟩ := ha
  have hc := subSym hb (firstRemainder h)
  rw [sub_sub_cancel] at hc
  have van := homogeneous_vanishes (firstHom h) (by
    intro x hx
    obtain ⟨C,hC⟩ := pointBound hc hx
    obtain ⟨R,hR⟩ := h.2.1.2.2
    exact ⟨C,R,fun ξ hξ => by simpa [hR ξ hξ] using hC ξ⟩)
  refine ⟨χ,fun i => p (i+1),hb,h.2.1,?_,?_⟩
  · intro j
    rw [show m-1-j = m-((j+1 : ℕ) : ℝ) by push_cast; ring]
    exact h.2.2.1 (j+1)
  intro N hN
  rw [show m-1-N = m-((N+1 : ℕ) : ℝ) by push_cast; ring]
  apply localSym (h.2.2.2 (N+1) (by omega))
  rintro ⟨x,ξ⟩ hz
  have he : χ ξ * p 0 (x,ξ) = 0 := by
    by_cases hξ : ξ = 0
    · rw [hξ,h.2.1.2.1.self_of_nhds,zero_mul]
    · rw [van x hz.1 ξ hξ,mul_zero]
  simp only [remainderSym,Finset.sum_range_succ',he,add_zero]

def dilate (n : ℕ) (r : ℝ) : Phase n →L[ℝ] Phase n :=
  (ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _)

lemma homD (ho : IsOpen U) (ha : HomogeneousOn U m a)
    (hs : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (v : Phase n) (k : ℝ)
    (hv : ∀ r : ℝ, 0 < r → dilate n r v = (r ^ k) • v) :
    HomogeneousOn U (m-k) (fun z => fderiv ℝ a z v) := by
  intro x hx ξ hξ r hr
  let z : Phase n := (x,ξ)
  have op : IsOpen (U ×ˢ {ξ : E n | ξ ≠ 0}) := ho.prod isClosed_singleton.isOpen_compl
  have hz : z ∈ U ×ˢ {ξ | ξ ≠ 0} := ⟨hx,hξ⟩
  have hd : dilate n r z ∈ U ×ˢ {ξ | ξ ≠ 0} := ⟨hx,smul_ne_zero hr.ne' hξ⟩
  have eq : a ∘ dilate n r =ᶠ[𝓝 z] (r ^ m) • a :=
    (op.eventually_mem hz).mono fun w hw => ha w.1 hw.1 w.2 hw.2 r hr
  have diff (w) (hw : w ∈ U ×ˢ {ξ | ξ ≠ 0}) :=
    (hs.contDiffAt (op.mem_nhds hw)).differentiableAt (by simp)
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [((diff _ hd).hasFDerivAt.comp z (dilate n r).hasFDerivAt).fderiv,
    fderiv_const_smul (diff _ hz)] at de
  have e := DFunLike.congr_fun de v
  change fderiv ℝ a (dilate n r z) (dilate n r v) = (r ^ m) • fderiv ℝ a z v at e
  rw [hv r hr,map_smul] at e
  change fderiv ℝ a (dilate n r z) v = _ • fderiv ℝ a z v
  rw [Real.rpow_sub hr,div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ (Real.rpow_pos_of_pos hr k).ne']

lemma homCross (ho : IsOpen U) (ha : HomogeneousOn U m a)
    (sa : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (hb : HomogeneousOn U l b)
    (sb : ContDiffOn ℝ ∞ b (U ×ˢ {ξ | ξ ≠ 0})) :
    HomogeneousOn U (m+l-1) (crossTerm a b) := by
  intro x hx ξ hξ r hr
  simp only [crossTerm,Finset.sum_apply,Pi.mul_apply,part_eq,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have f := homD ho ha sa (vec (.inr i)) 1 (by
    intro t _
    change ((0 : E n),t • axis i) = _
    simp [vec]) x hx ξ hξ r hr
  have g := homD ho hb sb (vec (.inl i)) 0 (by
    intro t _
    change (axis i,t • (0 : E n)) = _
    simp [vec]) x hx ξ hξ r hr
  dsimp only at f g
  rw [f,g,show m+l-1 = m-1+(l-0) by ring,Real.rpow_add hr,mul_smul,smul_mul_assoc,mul_smul_comm]

lemma homPrincipal (ho : IsOpen U) (ha : HomogeneousOn U m a)
    (sa : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (hb : HomogeneousOn U l b)
    (sb : ContDiffOn ℝ ∞ b (U ×ˢ {ξ | ξ ≠ 0})) :
    HomogeneousOn U (m+l-1) (principal a b) := by
  have h := homCross ho ha sa hb sb
  have k := homCross ho hb sb ha sa
  rw [add_comm l] at k
  intro x hx ξ hξ r hr
  simp only [principal,ham_eq,Pi.sub_apply,h x hx ξ hξ r hr,k x hx ξ hξ r hr,
    ← smul_sub,mul_smul_comm]

lemma raiseOrder (ha : IsSymbol U m a) (h : m ≤ l) : IsSymbol U l a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro K hu hk α β
  obtain ⟨C,hC,e⟩ := ha.2.2 K hu hk α β
  exact ⟨C,hC,fun x hx ξ => (e x hx ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (r1 ξ) (sub_le_sub h le_rfl)) hC)⟩

lemma cutoffLead {χ : E n → ℂ} {p : ℕ → Sym n} (h : ClassicalExpansion U m a χ p) :
    (fun z => χ z.2 * p 0 z) ∈ LeadingSymbol U m a := by
  have k := firstRemainder h
  have g := subSym h.1 (raiseOrder k (show m-1 ≤ m by linarith))
  rw [sub_sub_cancel] at g
  exact ⟨g,k⟩

lemma principalCongr {p q : Sym n} {z : Phase n}
    (h : a =ᶠ[𝓝 z] p) (k : b =ᶠ[𝓝 z] q) : principal a b z = principal p q z := by
  simp only [principal,hamilton,h.fderiv_eq (𝕜 := ℝ),k.fderiv_eq (𝕜 := ℝ)]

lemma highCut {χ : E n → ℂ} {R : ℝ} (h : ∀ ξ, R < ‖ξ‖ → χ ξ = 1)
    (a : Sym n) {x ξ : E n} (hξ : R < ‖ξ‖) :
    (fun z => χ z.2 * a z) =ᶠ[𝓝 (x,ξ)] a := by
  filter_upwards [(continuous_snd.norm.continuousAt (x := (x,ξ))).eventually
    (lt_mem_nhds hξ)] with z hz
  simp [h z.2 hz]

lemma principalClass {c p q : Sym n} (ha : PrincipalHomogeneous U m a p)
    (hb : PrincipalHomogeneous U l b q) (hc : ClassicalSymbol U (m+l-1) c)
    (hle : principal a b ∈ LeadingSymbol U (m+l-1) c) :
    PrincipalHomogeneous U (m+l-1) c (principal p q) := by
  obtain ⟨χ,A,hA,eA⟩ := ha
  obtain ⟨ψ,B,hB,eB⟩ := hb
  obtain ⟨θ,C,hC⟩ := hc
  have hp := homPrincipal hA.1.1 (firstHom hA) (hA.2.2.1 0).2
    (firstHom hB) (hB.2.2.1 0).2
  have hhom : HomogeneousOn U (m+l-1) (C 0 - principal (A 0) (B 0)) := by
    intro x hx ξ hξ r hr
    simp only [Pi.sub_apply,firstHom hC x hx ξ hξ r hr,hp x hx ξ hξ r hr,smul_sub]
  let f : Sym n := fun z => χ z.2 * A 0 z
  let g : Sym n := fun z => ψ z.2 * B 0 z
  have hrep : hamilton f g ∈ LeadingSymbol U (m+l-1) (hamilton a b) :=
    representatives_conditional hA.1 hB.1 (cutoffLead hA) (cutoffLead hB)
  have hr := (symbol_rules (constSym hA.1.1 (-Complex.I))).2.1 hrep.2
  rw [zero_add] at hr
  have hdiff : IsSymbol U (m+l-1-1) (principal a b - principal f g) := by
    convert hr using 1
    funext z
    exact (mul_sub _ _ _).symm
  have hf := subSym (firstRemainder hC) hle.2
  have ht := subSym (subSym hf hf) (subSym hf hdiff)
  have hv := homogeneous_vanishes hhom (by
    intro x hx
    obtain ⟨D,hD⟩ := pointBound ht hx
    obtain ⟨R,hR⟩ := hA.2.1.2.2
    obtain ⟨S,hS⟩ := hB.2.1.2.2
    obtain ⟨T,hT⟩ := hC.2.1.2.2
    refine ⟨D,max (max R S) T,?_⟩
    intro ξ hξ
    obtain ⟨hRS,h3⟩ := max_lt_iff.mp hξ
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hRS
    have eq : principal f g (x,ξ) = principal (A 0) (B 0) (x,ξ) :=
      principalCongr (highCut hR _ h1) (highCut hS _ h2)
    have e := hD ξ
    simp only [Pi.sub_apply,hT ξ h3,one_mul,eq] at e ⊢
    convert e using 2
    ring)
  refine ⟨θ,C,hC,?_⟩
  intro x hx ξ hξ
  have hn := (hA.1.1.prod (isClosed_singleton (x := (0 : E n))).isOpen_compl).eventually_mem
    (show (x,ξ) ∈ U ×ˢ ({0} : Set (E n))ᶜ from ⟨hx,hξ⟩)
  exact (principalCongr (a := p) (b := q) (p := A 0) (q := B 0)
    (hn.mono fun z hz => eA _ hz.1 _ hz.2) (hn.mono fun z hz => eB _ hz.1 _ hz.2)).trans
    (sub_eq_zero.mp (hv x hx ξ hξ)).symm

open ProperAction ProperCalculus
variable {Ω : Opens (E n)} {M N : Kernel Ω}

lemma supportSub : kernelSupport (M-N) ⊆ kernelSupport M ∪ kernelSupport N := by
  intro z hz
  by_contra h
  have hn (K : Kernel Ω) (hk : z ∉ kernelSupport K) :
      ∃ W : Set (Phase n), (IsOpen W ∧ W ⊆ kernelDomain Ω ∧
      ∀ φ : KernelTest Ω, tsupport φ ⊆ W → K φ = 0) ∧ z ∈ W := by
    by_contra H
    exact hk ⟨hz.1,H⟩
  obtain ⟨A,⟨ha,hu,ea⟩,hA⟩ := hn M (fun e => h (.inl e))
  obtain ⟨B,⟨hb,_,eb⟩,hB⟩ := hn N (fun e => h (.inr e))
  apply hz.2
  refine ⟨A ∩ B,⟨ha.inter hb,Set.inter_subset_left.trans hu,?_⟩,hA,hB⟩
  intro φ hφ
  rw [sub_apply,ea φ (hφ.trans Set.inter_subset_left),eb φ (hφ.trans Set.inter_subset_right),
    sub_self]

lemma properSub (hm : ProperlySupported M) (hn : ProperlySupported N) :
    ProperlySupported (M-N) := by
  intro C hu hc
  have aux (S : Set (Phase n)) (h : IsCompact (kernelSupport M ∩ S))
      (k : IsCompact (kernelSupport N ∩ S)) : IsCompact (kernelSupport (M-N) ∩ S) := by
    have he : kernelSupport (M-N) ∩ S =
        kernelSupport (M-N) ∩ ((kernelSupport M ∩ S) ∪ (kernelSupport N ∩ S)) := by
      rw [← Set.union_inter_distrib_right, ← Set.inter_assoc,
        Set.inter_eq_self_of_subset_left supportSub]
    rw [he]
    apply compact_support_piece (h.union k)
    exact Set.union_subset (fun _ h => h.1.1) (fun _ h => h.1.1)
  exact ⟨aux _ (hm C hu hc).1 (hn C hu hc).1,aux _ (hm C hu hc).2 (hn C hu hc).2⟩

lemma offSub (hm : SmoothOffDiagonal M) (hn : SmoothOffDiagonal N) :
    SmoothOffDiagonal (M-N) := by
  obtain ⟨k,hk,ek⟩ := hm
  obtain ⟨j,hj,ej⟩ := hn
  refine ⟨k-j,hk.sub hj,?_⟩
  intro φ hφ
  have aux (f : Phase n → ℂ)
      (h : ContDiffOn ℝ ∞ f {z | z ∈ kernelDomain Ω ∧ z.1 ≠ z.2}) :
      Integrable (fun z => f z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
    unfold euclideanVolume
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ tsupport φ
      · have ho : IsOpen {z : Phase n | z ∈ kernelDomain Ω ∧ z.1 ≠ z.2} :=
          (kernelDomain Ω).isOpen.inter (isOpen_ne_fun continuous_fst continuous_snd)
        exact (h.continuousOn.continuousAt (ho.mem_nhds (hφ hz))).mul φ.continuous.continuousAt
      · apply (continuousAt_const (y := (0 : ℂ))).congr
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem hz] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    · exact φ.hasCompactSupport.mul_left
  rw [sub_apply,ek φ hφ,ej φ hφ]
  unfold kernelPairing
  rw [← integral_sub (aux k hk) (aux j hj)]
  simp only [Pi.sub_apply,sub_mul]

def LocalConclusion (V : Opens (E n)) (m l : ℝ) (M : Kernel Ω) (a b : Sym n) :=
  ∃ c, HasLocalLeftSymbol V (m+l-1) M c ∧
    principal a b ∈ LeadingSymbol V (m+l-1) c ∧
    (ClassicalSymbol V m a → ClassicalSymbol V l b → ClassicalSymbol V (m+l-1) c) ∧
    ∀ p q, PrincipalHomogeneous V m a p → PrincipalHomogeneous V l b q →
      PrincipalHomogeneous V (m+l-1) c (principal p q)

theorem localCommutator (comp : Composition.Expected.composition)
    {K L : Kernel Ω} (hk : IsProperPsi m K) (hl : IsProperPsi l L) :
    ∃ M N : Kernel Ω, ProductKernel K L M ∧ ProductKernel L K N ∧
      SmoothOffDiagonal (M-N) ∧ ProperlySupported (M-N) ∧
      ∀ (V : Opens (E n)) (a b : Sym n),
        HasLocalLeftSymbol V m K a → HasLocalLeftSymbol V l L b →
        LocalConclusion V m l (M-N) a b := by
  obtain ⟨M,hM,pm,_,fm⟩ := comp hk hl
  obtain ⟨N,hN,pn,_,fn'⟩ := comp hl hk
  refine ⟨M,N,hM,hN,offSub pm.1.1 pn.1.1,properSub pm.2 pn.2,?_⟩
  intro V a b ha hb
  obtain ⟨c,hc,ec⟩ := fm V a b ha hb
  obtain ⟨d,hd,ed⟩ := fn' V b a hb ha
  obtain ⟨hs,hp⟩ := productDifference (localOrder ha) (localOrder hb) ec ed
  have cl (sa : ClassicalSymbol V m a) (sb : ClassicalSymbol V l b) :=
    lowerClass (classicalSub (ec.2.2 sa sb) (by rw [add_comm m]; exact ed.2.2 sb sa)) hs
  refine ⟨c-d,localDifference hc hd hs,hp,cl,?_⟩
  intro p q h1 h2
  apply principalClass h1 h2 _ hp
  obtain ⟨χ,A,f,_⟩ := h1
  obtain ⟨ψ,B,g,_⟩ := h2
  exact cl ⟨χ,A,f⟩ ⟨ψ,B,g⟩

open AmplitudeReduction
open private realized_add Realized from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

lemma ampSmaller {V : Opens (E n)} (h : V ≤ Ω) {p : E n × E n × E n → ℂ} (hp : IsAmplitude Ω m p) :
    IsAmplitude V m p := by
  refine ⟨V.isOpen,hp.2.1.mono (Set.prod_mono h (Set.prod_mono h Set.Subset.rfl)),?_⟩
  exact fun C hC hc D hD hd => hp.2.2 C (hC.trans h) hc D (hD.trans h) hd

lemma restrictAmp {V : Opens (E n)} (h : V ≤ Ω) {p : E n × E n × E n → ℂ}
    (hp : IsAmplitude Ω m p) (hM : IsAmplitudeKernel p M) :
    ∃ L : Kernel V, KernelRestriction M L ∧ IsAmplitudeKernel p L := by
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit (ampSmaller h hp)
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  exact ⟨L,⟨h,fun φ => tendsto_nhds_unique (hM χ hχ (extendKernelTest h φ)) (hL χ hχ φ)⟩,hL⟩

def TensorExt (n : ℕ) := ∀ {V : Opens (E n)} {K L : Kernel V},
  (∀ u v, kernelAction K u v = kernelAction L u v) → K = L

/-- On a relatively compact square, reduce the localized amplitude and identify its kernel by testing tensors. -/
lemma hasLocal (extK : TensorExt n) (hm : IsPsi m M) {S : Set (E n)}
    (hs : IsCompact S) (hu : S ⊆ Ω) (V : Opens (E n)) (hv : (V : Set _) ⊆ S) :
    ∃ a, HasLocalLeftSymbol V m M a := by
  obtain ⟨p,L,hp,hL,e⟩ := compact_representation hm (hs.prod hs) (Set.prod_mono hu hu)
  obtain ⟨P,⟨h,ep⟩,hP⟩ := restrictAmp (V := V) (Ω := Ω) (hv.trans hu) hp hL
  obtain ⟨X,q,hX,_,hq,agree,_⟩ := AmplitudeReduction.localization hp S hu hs
  have ha := (CompactSymbolTransform.reduction hX hX hq).2.2.1
  have sa : IsSymbol V m (CompactSymbolTransform.symbol q) :=
    ⟨V.isOpen,ha.2.1.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
      fun C _ hc => ha.2.2 C (Set.subset_univ _) hc⟩
  obtain ⟨A,hA,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude sa)
  have eq : P = A := by
    apply extK
    intro u v
    rw [KernelLimit.agreement sa hA]
    exact localized_action hP hX hX hq u v (fun x hx y hy =>
      subset_of_mem_nhdsSet agree (show (x,y) ∈ S ×ˢ S from ⟨hv (v.tsupport_subset hx),hv (u.tsupport_subset hy)⟩))
  subst P
  refine ⟨_,A,⟨h,?_⟩,sa,A,hA,?_⟩
  · intro φ
    exact (e _ (φ.tsupport_subset.trans (Set.prod_mono hv hv))).trans (ep φ)
  · exact ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

lemma localRealize (ha : HasLeftSymbol m M a) {x : E n} (hx : x ∈ Ω) :
    ∃ V : Opens (E n), x ∈ V ∧ ∃ L : Kernel V, KernelRestriction M L ∧
      ∃ p, IsAmplitude V m p ∧ IsAmplitudeKernel p L := by
  obtain ⟨sa,A,hA,k,hk,ek⟩ := ha
  obtain ⟨S,hs,hxS,hu⟩ := exists_compact_between (isCompact_singleton (x := x))
    Ω.isOpen (Set.singleton_subset_iff.mpr hx)
  let V : Opens (E n) := ⟨interior S,isOpen_interior⟩
  have hv : V ≤ Ω := interior_subset.trans hu
  obtain ⟨χ,hχ⟩ := compact_cutoff hs hu
  let g := fun z : Phase n => χ z.1 * χ z.2 * k z
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ ×ˢ tsupport χ
    · exact ((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).contDiffAt.mul
        (hk.contDiffAt ((kernelDomain Ω).isOpen.mem_nhds
          ⟨χ.tsupport_subset hz.1,χ.tsupport_subset hz.2⟩))
    have e : g =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [((isClosed_tsupport χ).prod (isClosed_tsupport χ)).isOpen_compl.mem_nhds hz]
        with w hw
      by_cases h1 : w.1 ∈ tsupport χ
      · have h2 : w.2 ∉ tsupport χ := fun h => hw ⟨h1,h⟩
        simp [g,image_eq_zero_of_notMem_tsupport h2]
      simp [g,image_eq_zero_of_notMem_tsupport h1]
    exact contDiffAt_const.congr_of_eventuallyEq e
  obtain ⟨p,hp,ep⟩ := smooth_amplitude hg V m
  obtain ⟨Q,hQ,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨B,⟨_,eb⟩,hB⟩ := restrictAmp hv (KernelLimit.leftAmplitude sa) hA
  refine ⟨V,hxS rfl,B+Q,⟨hv,?_⟩,realized_add
    ⟨_,ampSmaller hv (KernelLimit.leftAmplitude sa),hB⟩ ⟨p,hp,hQ⟩⟩
  intro φ
  rw [add_apply,← eb,ep Q hQ,← sub_eq_iff_eq_add',← sub_apply,ek]
  apply integral_congr_ae
  filter_upwards with w
  change k w * φ w = g w * φ w
  by_cases hw : w ∈ tsupport φ
  · have h := φ.tsupport_subset hw
    simp [g,(hχ _ (interior_subset h.1)).self_of_nhds,(hχ _ (interior_subset h.2)).self_of_nhds]
  simp [image_eq_zero_of_notMem_tsupport hw]

theorem ofTensorExt (extK : ∀ n, TensorExt n) (comp : Composition.Expected.composition) :
    Expected.commutator := by
  intro n Ω m l K L hk hl
  obtain ⟨M,N,hM,hN,ho,hp,f⟩ := localCommutator comp hk hl
  refine ⟨M,N,hM,hN,⟨⟨ho,?_⟩,hp⟩,f⟩
  intro x hx
  obtain ⟨S,hs,hxS,hu⟩ := exists_compact_between (isCompact_singleton (x := x))
    Ω.isOpen (Set.singleton_subset_iff.mpr hx)
  let V : Opens (E n) := ⟨interior S,isOpen_interior⟩
  obtain ⟨a,ha⟩ := hasLocal (extK n) hk.1 hs hu V interior_subset
  obtain ⟨b,hb⟩ := hasLocal (extK n) hl.1 hs hu V interior_subset
  obtain ⟨c,⟨C,⟨hv,ec⟩,hc⟩,_⟩ := f V a b ha hb
  obtain ⟨W,hw,D,⟨h,ed⟩,p,hp,hD⟩ := localRealize hc (x := x) (hxS rfl)
  exact ⟨W,hw,D,⟨h.trans hv,fun φ => (ec (extendKernelTest h φ)).trans (ed φ)⟩,p,hp,hD⟩

open ContDiffMapSupportedIn
namespace Density
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasureSpace W] [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)]
variable {S : Compacts (W)}
abbrev Stage (S : Compacts (W)) := ContDiffMapSupportedIn (W) ℂ ⊤ S
abbrev Jet (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (i : ℕ) := (W) [×i]→L[ℝ] ℂ
abbrev BJet (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (i : ℕ) := BoundedContinuousFunction (W) (Jet W i)
abbrev jet (S : Compacts (W)) (i : ℕ) : Stage S →L[ℝ] BJet W i :=
  structureMapCLM ℝ ⊤ i


lemma integral_range {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (L : Stage S →L[ℝ] B) {F : W → Stage S} (hf : Continuous F)
    (hc : HasCompactSupport F) :
    (∫ t, L (F t)) ∈ closure (Set.range L) := by
  let P := (LinearMap.range L.toLinearMap).topologicalClosure
  have : CompleteSpace P := (LinearMap.range L.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
  let G : W → P := fun t => ⟨L (F t),subset_closure ⟨F t,rfl⟩⟩
  have cg : Continuous G := (L.continuous.comp hf).subtype_mk _
  have hg : HasCompactSupport G := hc.comp_left
    (g := fun v => (⟨L v,subset_closure ⟨v,rfl⟩⟩ : P)) (Subtype.ext (map_zero L))
  change (∫ t, P.subtypeL (G t)) ∈ P
  rw [P.subtypeL.integral_comp_comm (cg.integrable_of_hasCompactSupport hg)]
  exact Subtype.property _

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 300000
lemma intCL {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (L : Stage S →L[ℝ] B) : Integrable (fun t => L (F t)) :=
  (L.continuous.comp hf).integrable_of_hasCompactSupport (hc.comp_left (g := L) (map_zero L))

lemma intBC {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (L : Stage S →L[ℝ] BoundedContinuousFunction W B) (x : W) :
    (∫ t, L (F t)) x = ∫ t, L (F t) x :=
  ((BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm
    (intCL (B := BoundedContinuousFunction W B) hf hc L)).symm

/-- A compact family of tests with pointwise integral zero also has zero integral at every derivative order. -/
lemma intJet {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (hz : ∀ x, (∫ t, F t x) = 0) (i : ℕ) : (∫ t, jet S i (F t)) = 0 := by
  have ii (j : ℕ) := intCL (B := BJet W j) hf hc (jet S j)
  have val (j : ℕ) (x : W) : (∫ t, jet S j (F t)) x =
      ∫ t, iteratedFDeriv ℝ j (F t) x := by
    rw [intBC (B := Jet W j) hf hc (jet S j)]
    simp only [jet,structureMapCLM_top_apply]
  have it (j : ℕ) (x : W) : Integrable (fun t => iteratedFDeriv ℝ j (F t) x) := by
    simpa only [ContinuousLinearMap.comp_apply,jet,BoundedContinuousFunction.evalCLM_apply,
      structureMapCLM_top_apply] using intCL (B := Jet W j) hf hc
      ((BoundedContinuousFunction.evalCLM ℝ x).comp (jet S j))
  induction i with
  | zero =>
    ext x v
    rw [val,ContinuousMultilinearMap.integral_apply (it 0 x)]
    simpa using hz x
  | succ i ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => W) ℂ
    let D := fun (x t : W) => e (iteratedFDeriv ℝ (i+1) (F t) x)
    have ed (x t : W) : D x t = fderiv ℝ (iteratedFDeriv ℝ i (F t)) x := by
      simp [D,iteratedFDeriv_succ_eq_comp_left,e]
    have iz : (fun x => ∫ t, iteratedFDeriv ℝ i (F t) x) = 0 := by
      funext x
      rw [← val,ih]; rfl
    ext x : 1
    rw [val]
    apply e.injective
    refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := Jet W (i+1)) (Fₗ := W →L[ℝ] Jet W i) e.toContinuousLinearEquiv.toContinuousLinearMap (it (i+1) x)).symm.trans ?_
    change (∫ t, D x t) = 0
    have idiff : HasFDerivAt (fun x => ∫ t, iteratedFDeriv ℝ i (F t) x) (∫ t, D x t) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
        (s := Set.univ) (bound := fun t => ‖jet S (i+1) (F t)‖) Filter.univ_mem
        (.of_forall fun y => (it i y).aestronglyMeasurable) (it i x)
      · exact (e.continuous.comp_aestronglyMeasurable (it _ x).aestronglyMeasurable)
      · exact .of_forall fun t y _ => by
          unfold D
          rw [e.norm_map]
          exact norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      · exact (ii _).norm
      · exact .of_forall fun t y _ => by
          rw [ed]
          exact ((F t).contDiff.differentiable_iteratedFDeriv (m := i) (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i)) y).hasFDerivAt
    rw [iz] at idiff
    exact idiff.unique (hasFDerivAt_const (0 : Jet W i) x)

/-- Integrate a finite collection of derivatives together with the functional in the closure of their joint range. -/
lemma intGraph {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (L : Stage S →L[ℝ] ℝ) (J : Stage S →L[ℝ] B) (hJ : (∫ t, J (F t)) = 0) :
    ((∫ t, L (F t)),(0 : B)) ∈ closure (Set.range (L.prod J)) := by
  have h := integral_range (B := ℝ × B) (L.prod J) hf hc
  have hi := intCL (B := ℝ × B) hf hc (L.prod J)

  exact (show (∫ t, L.prod J (F t)) = ((∫ t, L (F t)),(0 : B)) from Prod.ext
    ((ContinuousLinearMap.fst ℝ ℝ B).integral_comp_comm hi).symm
    (((ContinuousLinearMap.snd ℝ ℝ B).integral_comp_comm hi).symm.trans hJ)) ▸ h

lemma intPi {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (J : Stage S →L[ℝ] ((i : ι) → B i)) (hj : ∀ i, (∫ t, J (F t) i) = 0) :
    (∫ t, J (F t)) = 0 := by
  funext i
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := B) i).integral_comp_comm
    (intCL (B := (i : ι) → B i) hf hc J)).symm.trans (hj i)

lemma absEval {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (A : ∀ i, Stage S →L[ℝ] B i) (hj : ∀ i, (∫ t, A i (F t)) = 0)
    (L : Stage S →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (hy : 0 < ‖∫ t, L (F t)‖ / 2)
    (hs : ∀ v, (∀ i, ‖A i v‖ < r) → ‖L v‖ < ‖∫ t, L (F t)‖ / 2) : False := by
  let J := ContinuousLinearMap.pi A
  let y := ∫ t, L (F t)
  have ij := intPi (B := B) hf hc J hj
  have h := intGraph (B := ((i : ι) → B i)) hf hc L J ij
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp h (min r (‖y‖/2)) (lt_min hr hy)
  rw [Prod.dist_eq,max_lt_iff] at hv
  have small : ‖L v‖ < ‖y‖/2 := by
    apply hs
    intro i
    have b : ‖J v‖ < r := by simpa using (lt_min_iff.mp hv.2).1
    exact lt_of_le_of_lt (norm_le_pi_norm (J v) i) b
  have near : dist y (L v) < ‖y‖/2 := (lt_min_iff.mp hv.1).2
  have aux := dist_triangle y (L v) 0
  rw [dist_zero_right,dist_zero_right] at aux
  linarith
/-- Continuity on the fixed support space reduces the distributional integral to finitely many derivatives. -/
lemma intEval {F : W → Stage S} (hf : Continuous F) (hc : HasCompactSupport F)
    (hz : ∀ x, (∫ t, F t x) = 0) (L : Stage S →L[ℝ] ℝ) : (∫ t, L (F t)) = 0 := by
  classical
  let y := ∫ t, L (F t)
  by_contra hn
  have hy : 0 < ‖y‖ / 2 := half_pos (norm_pos_iff.mpr hn)
  have nh : ∀ᶠ v in 𝓝 (0 : Stage S), ‖L v‖ < ‖y‖ / 2 :=
    L.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simpa using hy))
  obtain ⟨⟨s,r⟩,hr,hs⟩ := (ContDiffMapSupportedIn.withSeminorms ℝ _ _ ⊤ S).hasBasis_zero_ball.mem_iff.mp nh
  refine absEval (B := fun i : s => BJet W i) hf hc (fun i => jet S i.val) (fun i => intJet hf hc hz i) L hr hy ?_
  intro v hv
  apply hs
  rw [Seminorm.ball_finset_sup _ _ _ hr,Finset.inf_eq_iInf]
  apply Set.mem_iInter₂.mpr
  intro i hi
  rw [Seminorm.mem_ball_zero]
  exact hv ⟨i,hi⟩

def shift (f g : W → ℂ) (hg : ContDiff ℝ ∞ g)
    (h : ∀ t x, f t ≠ 0 → g (x-t) ≠ 0 → x ∈ S) (t : W) : Stage S :=
  ⟨fun x => f t * g (x-t),contDiff_const.mul (hg.comp (contDiff_id.sub contDiff_const)),
    fun x hx => by
      change f t * g (x-t) = 0
      by_contra hn
      exact hx (h t x (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))⟩

omit [MeasureSpace W] [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)] in
lemma shiftCont {f g : W → ℂ} (hf : Continuous f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (h : ∀ t x, f t ≠ 0 → g (x-t) ≠ 0 → x ∈ S) :
    Continuous (shift f g hg h) := by
  apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
  intro i
  let T : Compacts W := ⟨tsupport g,hc⟩
  let G : Stage T := ⟨g,hg,fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  let H := fun t : W => (jet T i G).compContinuous ⟨fun x => x-t, continuous_id.sub continuous_const⟩
  have e (t x : W) : H t x = iteratedFDeriv ℝ i g (x-t) := by
    rw [show H t x = jet T i G (x-t) from rfl,jet,structureMapCLM_top_apply]; rfl
  have ch : Continuous H := by
    rw [Metric.continuous_iff]
    intro a ε he
    obtain ⟨δ,hd,he'⟩ := Metric.uniformContinuous_iff.mp
      ((hc.iteratedFDeriv (𝕜 := ℝ) i).uniformContinuous_of_continuous
        (hg.continuous_iteratedFDeriv (by simp))) (ε/2) (half_pos he)
    refine ⟨δ,hd,fun b hb => lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr ?_) (half_lt_self he)⟩
    intro x
    rw [e,e]
    exact (he' (by rw [dist_sub_left];exact hb : dist (x-b) (x-a) < δ)).le
  have eq : structureMapCLM ℝ ⊤ i ∘ shift f g hg h = fun t => f t • H t := by
    funext t
    ext x : 1
    simp only [Function.comp_apply,structureMapCLM_top_apply,BoundedContinuousFunction.smul_apply,e]
    change iteratedFDeriv ℝ i (f t • (fun y => g (y-t))) x = _
    rw [iteratedFDeriv_const_smul_apply (f := fun y => g (y-t)) (i := i)
      ((hg.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)),iteratedFDeriv_comp_sub]
  rw [eq]
  exact hf.smul ch

omit [MeasureSpace W] [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)] in
lemma shiftCompact {f g : W → ℂ} (hf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ t x, f t ≠ 0 → g (x-t) ≠ 0 → x ∈ S) :
    HasCompactSupport (shift f g hg h) := by
  apply hf.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro t ht
  by_contra h0
  apply ht
  ext x
  change f t * g (x-t) = 0
  rw [show f t = 0 from not_ne_iff.mp h0,zero_mul]

lemma swap [Measure.IsAddLeftInvariant (volume : Measure W)] [Measure.IsNegInvariant (volume : Measure W)] {f g : W → ℂ}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (h : ∀ t x, f t ≠ 0 → g (x-t) ≠ 0 → x ∈ S)
    (k : ∀ t x, g t ≠ 0 → f (x-t) ≠ 0 → x ∈ S) (L : Stage S →L[ℝ] ℝ) :
    (∫ t, L (shift f g dg h t)) = ∫ t, L (shift g f df k t) := by
  have c := shiftCont df.continuous dg cg h
  have d := shiftCont dg.continuous df cf k
  have a := shiftCompact cf dg h
  have b := shiftCompact cg df k
  rw [← sub_eq_zero, ← integral_sub (intCL c a L) (intCL d b L)]
  simp_rw [← map_sub]
  apply intEval (c.sub d) (a.sub b) _ L
  intro x
  change (∫ t, f t * g (x-t) - g t * f (x-t)) = 0
  have i (p q : W → ℂ) (cp : Continuous p) (cq : Continuous q) (hp : HasCompactSupport p) :
      Integrable (fun t => p t * q (x-t)) :=
    (cp.mul (cq.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hp.mul_right
  rw [integral_sub (i f g df.continuous dg.continuous cf) (i g f dg.continuous df.continuous cg),
    sub_eq_zero,← integral_sub_left_eq_self (fun t => f t * g (x-t)) volume x]
  simp [mul_comm]
end Density
open Density
open Metric
def bumpPair (b : ContDiffBump (0 : E n)) (t : Phase n) : ℂ :=
  ((b t.1 * b t.2 : ℝ) : ℂ)

lemma bumpSmooth (b : ContDiffBump (0 : E n)) : ContDiff ℝ ∞ (bumpPair b) :=
  Complex.ofRealCLM.contDiff.comp ((b.contDiff.comp contDiff_fst).mul
    (b.contDiff.comp contDiff_snd))

lemma bumpNear (b : ContDiffBump (0 : E n)) : bumpPair b =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [continuous_fst.continuousAt.eventually b.eventuallyEq_one,
    continuous_snd.continuousAt.eventually b.eventuallyEq_one] with t ht ht'
  simp [bumpPair,show b t.1 = 1 from ht,show b t.2 = 1 from ht']

lemma bumpBound (b : ContDiffBump (0 : E n)) {t : Phase n} (ht : bumpPair b t ≠ 0) :
    t ∈ closedBall 0 b.rOut := by
  have he : b t.1 * b t.2 ≠ 0 := fun h => ht (by simp [bumpPair,h])
  have h1 : t.1 ∈ ball 0 b.rOut := b.support_eq ▸ (show t.1 ∈ Function.support b from
    left_ne_zero_of_mul he)
  have h2 : t.2 ∈ ball 0 b.rOut := b.support_eq ▸ (show t.2 ∈ Function.support b from
    right_ne_zero_of_mul he)
  exact ball_subset_closedBall (show dist t 0 < b.rOut by rw [Prod.dist_eq];exact max_lt h1 h2)

lemma bumpCompact (b : ContDiffBump (0 : E n)) : HasCompactSupport (bumpPair b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ h => bumpBound b h) isClosed_closedBall)

lemma phaseHaar (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Phase n)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (E n)).prod (volume : Measure (E n)))
  infer_instance

lemma bumpTest (b : ContDiffBump (0 : E n)) (t : E n)
    (h : ∀ x ∈ closedBall 0 b.rOut, t+x ∈ Ω) :
    ∃ u : TestSpace Ω, ∀ x, u x = (b (x-t) : ℂ) := by
  let f := fun x => (b (x-t) : ℂ)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hs : tsupport f ⊆ closedBall t b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hy : x-t ∈ Function.support b := fun e => hx (by simp [f,e])
    rw [b.support_eq,mem_ball,dist_zero_right,← dist_eq_norm] at hy
    exact hy.le
  refine ⟨⟨f,hf,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,?_⟩,
    fun _ => rfl⟩
  intro x hx
  have hy : x-t ∈ closedBall 0 b.rOut := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]; exact hs hx
  simpa using h _ hy

lemma stageZero {K : Kernel Ω} (hk : ∀ u v, kernelAction K u v = 0)
    (φ : KernelTest Ω) {S : Compacts (Phase n)} (hs : (S : Set (Phase n)) ⊆ (kernelDomain Ω : Set (Phase n)))
    (b : ContDiffBump (0 : E n)) (t : Phase n)
    (h : ∀ t x, φ t ≠ 0 → bumpPair b (x-t) ≠ 0 → x ∈ S)
    (he : ∀ t ∈ tsupport φ, ∀ y ∈ closedBall 0 b.rOut, t+y ∈ S) :
    K (TestFunction.ofSupportedIn hs (shift φ (bumpPair b) (bumpSmooth b) h t)) = 0 := by
  by_cases hz : φ t = 0
  · have e : shift φ (bumpPair b) (bumpSmooth b) h t = 0 := by
      ext x
      change φ t * _ = 0
      rw [hz,zero_mul]
    rw [e]
    exact K.map_zero
  have hu := he t (subset_tsupport _ hz)
  obtain ⟨v,hv⟩ := bumpTest (Ω := Ω) b t.1 (fun x hx => (hs (hu (x,0)
    (by rw [mem_closedBall,Prod.dist_eq]; exact max_le hx (by simp [b.rOut_pos.le])))).1)
  obtain ⟨u,hu'⟩ := bumpTest (Ω := Ω) b t.2 (fun x hx => (hs (hu (0,x)
    (by rw [mem_closedBall,Prod.dist_eq]; exact max_le (by simp [b.rOut_pos.le]) hx))).2)
  have e : TestFunction.ofSupportedIn hs (shift φ (bumpPair b) (bumpSmooth b) h t) =
      φ t • kernelTensor v u := by
    apply TestFunction.ext
    intro x
    change φ t * bumpPair b (x-t) = φ t * (v x.1 * u x.2)
    simp [hv,hu',bumpPair]
  rw [e,map_smul,show K (kernelTensor v u) = 0 from hk u v,smul_zero]

/-- Average translates of a product bump against the test. Interchanging the two factors would give a strictly positive integral if the kernel did not vanish on the test. -/
lemma tensorZero {K : Kernel Ω} (hk : ∀ u v, kernelAction K u v = 0)
    (φ : KernelTest Ω) : K φ = 0 := by
  have := phaseHaar n
  have hneg : Measure.IsNegInvariant (volume : Measure (Phase n)) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  by_contra hn
  obtain ⟨D,hD,hφ,hU⟩ := exists_compact_between φ.hasCompactSupport
    (kernelDomain Ω).isOpen φ.tsupport_subset
  let S : Compacts (Phase n) := ⟨D,hD⟩
  have hs : (S : Set (Phase n)) ⊆ (kernelDomain Ω : Set (Phase n)) := hU
  have ho : IsOpen {p : Phase n × Phase n | p.1+p.2 ∈ interior D} :=
    isOpen_interior.preimage (continuous_fst.add continuous_snd)
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ := generalized_tube_lemma φ.hasCompactSupport
    (isCompact_singleton (x := (0 : Phase n))) ho (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change x+y ∈ interior D
      rw [show y = 0 from hy,add_zero]; exact hφ hx)
  obtain ⟨r,hr,er⟩ := nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds (h0 rfl))
  have big (t) (ht : t ∈ tsupport φ) (y) (hy : y ∈ closedBall 0 r) : t+y ∈ S :=
    interior_subset (hAB (show (t,y) ∈ A ×ˢ B from ⟨hA ht,er hy⟩))
  let a : ContDiffBump (0 : E n) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hsft (b : ContDiffBump (0 : E n)) (hb : b.rOut ≤ r)
      (t x : Phase n) (ht : bumpPair b t ≠ 0) (hx : φ (x-t) ≠ 0) : x ∈ S := by
    simpa using big (x-t) (subset_tsupport φ hx) t (closedBall_subset_closedBall hb (bumpBound b ht))
  let G := shift (bumpPair a) φ φ.contDiff (hsft a le_rfl)
  let J : Stage S →L[ℝ] KernelTest Ω := TestFunction.ofSupportedInCLM ℝ hs
  let L : Stage S →L[ℝ] ℝ := (innerSL ℝ (K φ)).comp ((K.restrictScalars ℝ).comp J)
  have E0 : J (G 0) = φ := by
    apply TestFunction.ext
    intro x
    change bumpPair a 0 * φ (x-0) = φ x
    rw [(bumpNear a).self_of_nhds,one_mul,sub_zero]
  have pos : 0 < L (G 0) := by
    change 0 < ⟪K φ,K (J (G 0))⟫_ℝ
    rw [E0,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have cg : Continuous G := shiftCont (bumpSmooth a).continuous φ.contDiff φ.hasCompactSupport _
  obtain ⟨s,hs',es⟩ := nhds_basis_closedBall.mem_iff.mp
    (show {t | 0 < L (G t)} ∩ {t | bumpPair a t = 1} ∩ closedBall 0 r ∈ 𝓝 0 from
      inter_mem (inter_mem ((L.continuous.comp cg).continuousAt.eventually (lt_mem_nhds pos))
        (bumpNear a)) (closedBall_mem_nhds _ hr))
  let b : ContDiffBump (0 : E n) := ⟨min s r/2,min s r,half_pos (lt_min hs' hr),
    half_lt_self (lt_min hs' hr)⟩
  have br : b.rOut ≤ r := min_le_right _ _
  have eb (t : Phase n) (ht : bumpPair b t ≠ 0) :=
    es (closedBall_subset_closedBall (show b.rOut ≤ s from min_le_left _ _) (bumpBound b ht))
  have left (t x : Phase n) (ht : φ t ≠ 0) (hx : bumpPair b (x-t) ≠ 0) : x ∈ S := by
    simpa using big t (subset_tsupport φ ht) (x-t) (eb _ hx).2
  let H := shift (bumpPair b) φ φ.contDiff (hsft b br)
  have zero : (∫ t, L (H t)) = 0 := by
    unfold H
    rw [← Density.swap φ.contDiff (bumpSmooth b) φ.hasCompactSupport
      (bumpCompact b) left (hsft b br) L]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    have e := stageZero hk φ hs b t left
      (fun z hz y hy => big z hz y (closedBall_subset_closedBall br hy))
    exact (congrArg (innerSL ℝ (K φ)) e).trans (map_zero _)
  have ch : Continuous H := shiftCont (bumpSmooth b).continuous φ.contDiff φ.hasCompactSupport _
  have cpt : HasCompactSupport H := shiftCompact (bumpCompact b) φ.contDiff _
  have hnneg : 0 ≤ fun t => L (H t) := by
    intro t
    change 0 ≤ L (H t)
    by_cases ht : bumpPair b t = 0
    · have eq : H t = 0 := by
        ext x
        change bumpPair b t * _ = 0
        rw [ht,zero_mul]
      rw [eq,map_zero]
    have he : H t = (b t.1 * b t.2 : ℝ) • G t := by
      ext x
      change bumpPair b t * φ (x-t) = (b t.1 * b t.2 : ℝ) • (bumpPair a t * φ (x-t))
      rw [(eb t ht).1.2,one_mul,Complex.real_smul]; rfl
    rw [he,map_smul,smul_eq_mul]
    exact mul_nonneg (mul_nonneg b.nonneg b.nonneg) (le_of_lt (eb t ht).1.1)
  have eq0 : H 0 = G 0 := by
    ext x
    change bumpPair b 0 * φ (x-0) = bumpPair a 0 * φ (x-0)
    rw [(bumpNear b).self_of_nhds,(bumpNear a).self_of_nhds]
  exact (integral_pos_of_integrable_nonneg_nonzero (L.continuous.comp ch)
    (intCL ch cpt L) hnneg (x := 0) (by change L (H 0) ≠ 0; rw [eq0];exact pos.ne')).ne' zero

theorem tensorExt (n : ℕ) : TensorExt n := by
  intro V K L h
  apply ContinuousLinearMap.ext
  intro φ
  exact sub_eq_zero.mp (tensorZero (K := K-L)
    (fun u v => sub_eq_zero.mpr (h u v)) φ)

theorem commutator_conditional (comp : Composition.Expected.composition) :
    Expected.commutator :=
  ofTensorExt tensorExt comp

end JointExpansions.AN19.Commutator

theorem _root_.«JointExpansions».«AN19».«Commutator».«commutator» : _root_.«JointExpansions».«AN19».«Commutator».«Expected».«commutator» :=
  @_root_.«JointExpansions».«AN19».«Commutator».«commutator_conditional» (@_root_.«JointExpansions».«AN19».«Composition».«composition»)
theorem _root_.«JointExpansions».«AN19».«Commutator».«invariance» : _root_.«JointExpansions».«AN19».«Commutator».«Expected».«invariance» :=
  @_root_.«JointExpansions».«AN19».«Commutator».«invariance_conditional»
theorem _root_.«JointExpansions».«AN19».«Commutator».«representatives» : _root_.«JointExpansions».«AN19».«Commutator».«Expected».«representatives» :=
  @_root_.«JointExpansions».«AN19».«Commutator».«representatives_conditional»
