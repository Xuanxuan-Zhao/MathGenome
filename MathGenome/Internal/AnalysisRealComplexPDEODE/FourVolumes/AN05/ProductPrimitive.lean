import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ProductPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CauchyTransform

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace FourVolumes.AN05.ProductPrimitive
open FormCalculus CauchyTransform
variable {n p q : ℕ} {a b : FunctionForm n} {U : Set (Cn n)}

private def sign (I J : Finset (Fin n)) (j : Fin n) :=
  (-1 : ℂ)^I.card * rankSign j J

private lemma coeff (a : FunctionForm n) (I J : Finset (Fin n)) (x : Cn n) :
    formDelBar a I J x = ∑ j ∈ J, sign I J j * partialZBar j (a I (J.erase j)) x := by
  simp [formDelBar, formDerivative, Finset.sum_apply, createBar, ite_apply,
    ← Finset.sum_filter, sign]

private lemma van {f : Cn n → ℂ} (hU : IsOpen U) (hf : ∀ x ∈ U, f x = 0)
    (j : Fin n) {x} (hx : x ∈ U) : partialZBar j f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [hU.mem_nhds hx] using hf
  rw [partialZBar, partialX, partialY, he.lineDeriv_eq, he.lineDeriv_eq]; simp [lineDeriv]

private lemma single (a : FunctionForm n) (I J : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ J) (hU : IsOpen U) (hz : ∀ K, j ∈ K → ∀ x ∈ U, a I K x = 0)
    {x} (hx : x ∈ U) :
    formDelBar a I J x = sign I J j * partialZBar j (a I (J.erase j)) x := by
  rw [coeff, Finset.sum_eq_single_of_mem j hj]
  intro k _ hk
  rw [van hU (hz _ (Finset.mem_erase.mpr ⟨Ne.symm hk,hj⟩)) k hx, mul_zero]

private lemma cr (hU : IsOpen U) (hc : agreesOn U (formDelBar a) 0)
    (j : Fin n) (hz : ∀ I J, j ∈ J → ∀ x ∈ U, a I J x = 0)
    (I J) {x} (hx : x ∈ U) : partialZBar j (a I J) x = 0 := by
  by_cases hj : j ∈ J
  · exact van hU (hz I J hj) j hx
  have h : formDelBar a I (insert j J) x = 0 := hc I _ hx
  rw [single a _ _ j (Finset.mem_insert_self ..) hU (hz I) hx,
    Finset.erase_insert hj] at h
  exact (mul_eq_zero.mp h).resolve_left (by unfold sign rankSign; simp)

private lemma crOfHolo {f : Cn n → ℂ} (hU : IsOpen U) (h : HolomorphicOn f U)
    (j : Fin n) {x} (hx : x ∈ U) : partialZBar j f x = 0 := by
  have d := ((holomorphicIff hU).mp h).differentiableAt (hU.mem_nhds hx)
  have r := d.hasFDerivAt.restrictScalars ℝ
  rw [partialZBar, partialX, partialY, r.differentiableAt.lineDeriv_eq_fderiv,
    r.differentiableAt.lineDeriv_eq_fderiv, r.fderiv]
  have e : (Pi.single j Complex.I : Cn n) = Complex.I • (Pi.single j 1 : Cn n) := by
    ext k; by_cases hk : k = j <;> simp [hk]
  simp [e, ← mul_assoc]

theorem kernel : Expected.kernel := by
  intro n p U hU a hd ha
  constructor
  · intro hc I J
    apply holomorphicOfCR hU ((ha I J).of_le (by simp))
    intro x hx j
    apply cr hU hc j _ I J hx
    intro K L hj y _
    have : a K L = 0 := by
      by_contra hn
      exact (Finset.card_pos.mpr ⟨j,hj⟩).ne' (hd K L hn).2
    rw [this]; rfl
  · intro h I J x hx
    rw [coeff]
    exact Finset.sum_eq_zero fun j _ => by rw [crOfHolo hU (h I _) j hx, mul_zero]

private lemma smoothD (hU : IsOpen U) (ha : SmoothFormOn U a) :
    SmoothFormOn U (formDelBar a) := by
  intro I J
  rw [show formDelBar a I J = _ from funext (coeff a I J)]
  apply ContDiffOn.sum
  intro j _
  have l := line_smooth (U := ⟨U,hU⟩) (ha I (J.erase j))
  exact contDiffOn_const.mul (((l _).add (contDiffOn_const.mul (l _))).div_const _)

private lemma addD (hU : IsOpen U) (ha : SmoothFormOn U a) (hb : SmoothFormOn U b) :
    agreesOn U (formDelBar (a + b)) (formDelBar a + formDelBar b) ∧
    agreesOn U (formDelBar (a - b)) (formDelBar a - formDelBar b) := by
  constructor <;> intro I J x hx <;>
    simp only [Pi.add_apply, Pi.sub_apply, coeff, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _
  all_goals
    have da := ((ha I (J.erase j) x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have db := ((hb I (J.erase j) x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    simp only [partialZBar, partialX, partialY, (da.add db).lineDeriv_eq_fderiv,
      (da.sub db).lineDeriv_eq_fderiv, da.lineDeriv_eq_fderiv, db.lineDeriv_eq_fderiv,
      fderiv_add da db, fderiv_sub da db, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    ring

private lemma degreeD (hd : HasBidegree p q a) : HasBidegree p (q+1) (formDelBar a) := by
  intro I J hn
  by_contra he
  apply hn
  funext x
  rw [coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have h : a I (J.erase j) = 0 := by
    by_contra h
    obtain ⟨hi,hj'⟩ := hd I _ h
    exact he ⟨hi, by rw [← hj', Finset.card_erase_add_one hj]⟩
  rw [van isOpen_univ (f := a I (J.erase j)) (by simp [h]) j (mem_univ x), mul_zero]
  
private lemma scaled {f : Cn n → ℂ} {x} (d : DifferentiableAt ℝ f x)
    (c : ℂ) (j : Fin n) :
    partialZBar j (fun z => c * f z) x = c * partialZBar j f x := by
  have r := d.hasFDerivAt.const_mul c
  rw [partialZBar, partialZBar, partialX, partialY, partialX, partialY,
    (r.hasLineDerivAt _).lineDeriv, (r.hasLineDerivAt _).lineDeriv,
    d.lineDeriv_eq_fderiv, d.lineDeriv_eq_fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma cutoff {V W : Set ℂ} (hv : IsCompact (closure V)) (hw : IsOpen W)
    (hs : closure V ⊆ W) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      ∀ z ∈ V, g z = 1 := by
  obtain ⟨O,ho,hvo,how,hco⟩ := exists_open_between_and_isCompact_closure hv hw hs
  obtain ⟨ρ,hρ,-,hr,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hv.isClosed hvo
  let g : ℂ → ℂ := fun x => ρ x
  have ht : tsupport g ⊆ closure O := by
    apply closure_mono
    rw [← hr]
    simp [g, Function.support]
  refine ⟨g, Complex.ofRealCLM.contDiff.comp hρ, hco.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans how, fun z hz => ?_⟩
  simp [g, (he z).mp (subset_closure hz)]

private lemma upd (j : Fin n) : ContDiff ℝ ∞
    (fun y : Cn n × ℂ => Function.update y.1 j y.2) := by
  apply contDiff_pi.mpr
  intro k
  by_cases h : k = j
  · subst k; simpa using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Cn n × ℂ → ℂ))
  · simp only [Function.update_of_ne h]
    exact (contDiff_apply ℝ (fun _ : Fin n => ℂ) k).comp contDiff_fst

private abbrev box (W : Fin n → Set ℂ) : Set (Cn n) := univ.pi W

private lemma boxOpen {W : Fin n → Set ℂ} (hw : ∀ i, IsOpen (W i)) :
    IsOpen (box W) := isOpen_set_pi (finite_univ) fun i _ => hw i

private lemma cauchyI (f : ℂ → ℂ) (z : ℂ) :
    cauchyTransform (fun w => Complex.I * f w) z = Complex.I * cauchyTransform f z := by
  simp only [cauchyTransform, mul_div_assoc, integral_const_mul]
  ring

private lemma alongOther (j k : Fin n) (hk : k ≠ j) (f : Cn n → ℂ) (g : ℂ → ℂ)
    (x : Cn n) (w v : ℂ) :
    lineDeriv ℝ (fun y : Cn n × ℂ => g y.2 * f (Function.update y.1 j y.2))
      (x,w) (Pi.single k v, 0) =
    lineDeriv ℝ (fun z => g w * f z) (Function.update x j w) (Pi.single k v) := by
  have e (t : ℝ) : Function.update (x + t • (Pi.single k v : Cn n)) j w =
      Function.update x j w + t • (Pi.single k v : Cn n) := by
    ext i
    by_cases h : i = j <;> simp [h, Ne.symm hk]
  simp [lineDeriv, e]

private lemma scalar {W : Fin n → Set ℂ} (hw : ∀ i, IsOpen (W i))
    (j : Fin n) {V : Set ℂ} (hv : IsCompact (closure V)) (hs : closure V ⊆ W j)
    (f : Cn n → ℂ) (hf : ContDiffOn ℝ ∞ f (box W)) :
    ∃ b : Cn n → ℂ, ContDiffOn ℝ ∞ b (box W) ∧
      (∀ x ∈ box W, x j ∈ V → partialZBar j b x = f x) ∧
      ∀ k, k ≠ j → (∀ x ∈ box W, partialZBar k f x = 0) →
        ∀ x ∈ box W, partialZBar k b x = 0 := by
  obtain ⟨g,hg,hc,ht,he⟩ := cutoff hv (hw j) hs
  let A := fun (x : Cn n) (w : ℂ) => g w * f (Function.update x j w)
  let T := fun y : Cn n × ℂ => cauchyTransform (A y.1) y.2
  let b := fun x : Cn n => T (x,x j)
  have ho := boxOpen hw
  have op := ho.prod (isOpen_univ (X := ℂ))
  have inside {x} (hx : x ∈ box W) {w} (h : w ∈ W j) :
      Function.update x j w ∈ box W := by
    intro i hi
    by_cases e : i = j
    · subst i; simpa using h
    · rw [Function.update_of_ne e]; exact hx i hi
  have outside (x : Cn n) (w : ℂ) (h : w ∉ tsupport g) : A x w = 0 := by
    simp [A, image_eq_zero_of_notMem_tsupport h]
  have ha : ContDiffOn ℝ ∞ (Function.uncurry A) (box W ×ˢ univ) := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    by_cases h : y.2 ∈ tsupport g
    · exact (hg.comp contDiff_snd).contDiffAt.mul
        (((hf _ (inside hy.1 (ht h))).contDiffAt (ho.mem_nhds (inside hy.1 (ht h)))).comp
          y (upd j).contDiffAt)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport g).isOpen_compl.mem_nhds h)] with z hz using outside _ _ hz
  have loc : ∀ p ∈ box W, ∃ s : Set (Cn n), IsOpen s ∧ p ∈ s ∧ s ⊆ box W ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ q w, q ∈ s → w ∉ K → A q w = 0 :=
    fun _ hp => ⟨_,ho,hp,Subset.rfl,_,hc,fun q w _ => outside q w⟩
  obtain ⟨hT,dT⟩ := transformParameters (box W) A ho ha loc
  have hb : ContDiffOn ℝ ∞ b (box W) :=
    hT.comp (contDiff_id.prodMk (contDiff_apply ℝ (fun _ : Fin n => ℂ) j)).contDiffOn
      (fun _ hx => ⟨hx,trivial⟩)
  refine ⟨b,hb,?_,?_⟩
  · intro x hx hj
    have hax : ContDiff ℝ ∞ (A x) :=
      ha.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hx,trivial⟩)
    obtain ⟨hd,sol,-⟩ := transformSolution (A x) hax (HasCompactSupport.intro hc (outside x))
    have line (v : ℂ) : lineDeriv ℝ b x (Pi.single j v) =
        fderiv ℝ (cauchyTransform (A x)) (x j) v := by
      rw [← (hd.differentiable (by simp) (x j)).lineDeriv_eq_fderiv]
      have E (t : ℝ) : A (x + t • (Pi.single j v : Cn n)) = A x := by
        funext w
        have e : Function.update (x + t • (Pi.single j v : Cn n)) j w = Function.update x j w := by
          ext i
          by_cases h : i = j <;> simp [h]
        simp [A,e]
      simp [lineDeriv,b,T,E]
    rw [partialZBar, partialX, partialY, line, line]
    change planeDbar (cauchyTransform (A x)) (x j) = _
    rw [sol]; simp [A,he _ hj]
  · intro k hk hz x hx
    have line (v : ℂ) : lineDeriv ℝ b x (Pi.single k v) =
        cauchyTransform (fun w => lineDeriv ℝ (fun z => g w * f z)
          (Function.update x j w) (Pi.single k v)) (x j) := by
      have dt : DifferentiableAt ℝ T (x,x j) :=
        ((hT _ ⟨hx,trivial⟩).contDiffAt (op.mem_nhds ⟨hx,trivial⟩)).differentiableAt (by simp)
      have e : lineDeriv ℝ b x (Pi.single k v) =
          lineDeriv ℝ T (x,x j) (Pi.single k v,0) := by
        simp [lineDeriv,b, Ne.symm hk, Prod.mk_add_mk]
      rw [e,dt.lineDeriv_eq_fderiv]
      unfold T
      rw [dT _ hx]
      refine congrArg (fun F => cauchyTransform F (x j)) ?_
      funext w
      have da := ((ha (x,w) ⟨hx,trivial⟩).contDiffAt
        (op.mem_nhds ⟨hx,trivial⟩)).differentiableAt (by simp)
      rw [← da.lineDeriv_eq_fderiv]
      exact alongOther j k hk f g x w v
    have rel (w : ℂ) : lineDeriv ℝ (fun z => g w * f z)
        (Function.update x j w) (Pi.single k Complex.I) =
        Complex.I * lineDeriv ℝ (fun z => g w * f z)
          (Function.update x j w) (Pi.single k 1) := by
      by_cases h : w ∈ tsupport g
      · have hi := inside hx (ht h)
        have df := ((hf _ hi).contDiffAt (ho.mem_nhds hi)).differentiableAt (by simp)
        have z := scaled df (g w) k
        rw [hz _ hi,mul_zero,partialZBar,partialX,partialY,div_eq_zero_iff] at z
        rw [eq_neg_of_add_eq_zero_left (z.resolve_right (by norm_num))]
        simp [← mul_assoc]
      · simp [image_eq_zero_of_notMem_tsupport h, lineDeriv]
    rw [partialZBar,partialX,partialY,line,line]
    simp_rw [rel,cauchyI]
    simp [← mul_assoc]

/-- Only indices in s can occur in the antiholomorphic block on U. -/
private def active (s : Finset (Fin n)) (U : Set (Cn n)) (a : FunctionForm n) :=
  ∀ k, k ∉ s → ∀ I J, k ∈ J → ∀ x ∈ U, a I J x = 0

private lemma eliminate {W : Fin n → Set ℂ} (hw : ∀ i, IsOpen (W i))
    (j : Fin n) {V : Set ℂ} (hv : IsCompact (closure V)) (hs : closure V ⊆ W j)
    (s : Finset (Fin n)) (ha : SmoothFormOn (box W) a)
    (hd : HasBidegree p q a) (hc : agreesOn (box W) (formDelBar a) 0)
    (hz : active (insert j s) (box W) a) :
    ∃ b : FunctionForm n, HasBidegree p (q-1) b ∧ SmoothFormOn (box W) b ∧
      active s {x ∈ box W | x j ∈ V} (a - formDelBar b) := by
  classical
  have ho := boxOpen hw
  have aux (I J : Finset (Fin n)) :
      ∃ g : Cn n → ℂ, ContDiffOn ℝ ∞ g (box W) ∧
        (g ≠ 0 → j ∉ J ∧ I.card = p ∧ J.card = q-1 ∧ J ⊆ s) ∧
        (j ∉ J → ∀ x ∈ box W, x j ∈ V →
          partialZBar j g x = sign I (insert j J) j * a I (insert j J) x) ∧
        ∀ k, k ∉ insert j s → ∀ x ∈ box W, partialZBar k g x = 0 := by
    by_cases h : j ∈ J ∨ ∀ x ∈ box W, a I (insert j J) x = 0
    · refine ⟨0,contDiffOn_const,by simp,?_,?_⟩
      · intro hj x hx _
        rw [van ho (f := 0) (by simp) j hx, h.resolve_left hj x hx, mul_zero]
      · intro k _ x hx
        exact van ho (by simp) k hx
    push Not at h
    obtain ⟨hj,x,hx,hne⟩ := h
    obtain ⟨hi,hq⟩ := hd I (insert j J) (fun e => hne (by rw [e]; rfl))
    rw [Finset.card_insert_of_notMem hj] at hq
    have sub : J ⊆ s := by
      intro k hk
      by_contra hks
      have hkj : k ≠ j := fun e => hj (e ▸ hk)
      exact hne (hz k (by simp [hkj,hks]) I _ (Finset.mem_insert_of_mem hk) x hx)
    let c := sign I (insert j J) j
    obtain ⟨g,hg,sol,prev⟩ := scalar hw j hv hs (fun y => c * a I (insert j J) y)
      (contDiffOn_const.mul (ha I _))
    refine ⟨g,hg,fun _ => ⟨hj,hi,by omega,sub⟩,fun _ => sol,?_⟩
    intro k hk
    apply prev k (fun e => hk (by simp [e]))
    intro y hy
    have d := ((ha I (insert j J) y hy).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    rw [scaled d,cr ho hc k (hz k hk) _ _ hy,mul_zero]
  choose b hb bd sol prev using aux
  refine ⟨b,fun I J h => ⟨(bd I J h).2.1,(bd I J h).2.2.1⟩,hb,?_⟩
  intro k hk I J hJ x hx
  change a I J x - formDelBar b I J x = 0
  apply sub_eq_zero.mpr
  rw [single b I J k hJ ho (by
    intro K hK y _
    have e : b I K = 0 := by
      by_contra hn
      exact hk ((bd I K hn).2.2.2 hK)
    rw [e]; rfl) hx.1]
  by_cases e : k = j
  · subst k
    rw [sol I (J.erase j) (by simp) x hx.1 hx.2,
      Finset.insert_erase hJ, ← mul_assoc, show sign I J j * sign I J j = 1 from
        squareSign _ _ _, one_mul]
  · have h : k ∉ insert j s := by simp [e,hk]
    rw [prev I _ k h x hx.1,mul_zero,hz k h I J hJ x hx.1]

private lemma solve (V : Fin n → Set ℂ) (hv : ∀ i, IsOpen (V i))
    (hcpt : ∀ i, IsCompact (closure (V i))) (hq : 1 ≤ q)
    (s : Finset (Fin n)) (W : Fin n → Set ℂ) (hw : ∀ i, IsOpen (W i))
    (hs : ∀ i, V i ⊆ W i) (hr : ∀ i ∈ s, closure (V i) ⊆ W i)
    (a : FunctionForm n) (hd : HasBidegree p q a) (ha : SmoothFormOn (box W) a)
    (hc : agreesOn (box W) (formDelBar a) 0) (hz : active s (box W) a) :
    ∃ b : FunctionForm n, HasBidegree p (q-1) b ∧ SmoothFormOn (box V) b ∧
      agreesOn (box V) (formDelBar b) a := by
  induction s using Finset.induction_on generalizing W a with
  | empty =>
    refine ⟨0,by intro I J; simp,fun _ _ => contDiffOn_const,?_⟩
    intro I J x hx
    have z : a I J x = 0 := by
      by_cases h : a I J = 0
      · rw [h]; rfl
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < J.card by rw [(hd I J h).2]; exact hq)
      exact hz j (by simp) I J hj x (fun i hi => hs i (hx i hi))
    rw [z,coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [van isOpen_univ (f := (0 : FunctionForm n) I (J.erase j)) (by simp) j (mem_univ x),
      mul_zero]
  | @insert j s hj ih =>
    obtain ⟨b,bd,hb,rem⟩ := eliminate hw j (hcpt j) (hr j (by simp)) s ha hd hc hz
    let W' := Function.update W j (V j)
    have hw' : ∀ i, IsOpen (W' i) := by
      intro i
      by_cases h : i = j
      · subst i; simpa [W'] using hv j
      · simpa [W',h] using hw i
    have hs' : ∀ i, V i ⊆ W' i := by
      intro i
      by_cases h : i = j
      · simp [W',h]
      · simpa [W',h] using hs i
    have hr' : ∀ i ∈ s, closure (V i) ⊆ W' i := by
      intro i hi
      have h : i ≠ j := fun e => hj (e ▸ hi)
      simpa [W',h] using hr i (Finset.mem_insert_of_mem hi)
    have sub : box W' ⊆ box W := by
      intro x hx i hi
      by_cases h : i = j
      · subst i; exact hs j (by simpa [W'] using hx j hi)
      · simpa [W',h] using hx i hi
    have r := smoothD (boxOpen hw) hb
    have dr : HasBidegree p q (formDelBar b) := by
      simpa [Nat.sub_add_cancel hq] using degreeD bd
    have rd : HasBidegree p q (a - formDelBar b) := by
      intro I J h
      by_cases e : a I J = 0
      · exact dr I J (fun f => h (by simp [e,f]))
      · exact hd I J e
    have rs : SmoothFormOn (box W') (a - formDelBar b) :=
      fun I J => ((ha I J).sub (r I J)).mono sub
    have rc : agreesOn (box W') (formDelBar (a - formDelBar b)) 0 := by
      intro I J x hx
      have dd := (smoothIdentities ⟨box W,boxOpen hw⟩ b hb).2.2.2.1
      rw [(addD (boxOpen hw) ha r).2 I J (sub hx)]
      change formDelBar a I J x - formDelBar (formDelBar b) I J x = 0
      rw [hc I J (sub hx),dd I J (sub hx),sub_self]
    have rz : active s (box W') (a - formDelBar b) :=
      fun k hk I J h x hx => rem k hk I J h x
        ⟨sub hx,by simpa [W'] using hx j (mem_univ j)⟩
    obtain ⟨c,cd,ch,ce⟩ := ih W' hw' hs' hr' _ rd rs rc rz
    have bs : SmoothFormOn (box V) b :=
      fun I J => (hb I J).mono (fun _ hx i hi => hs i (hx i hi))
    refine ⟨b+c,?_,fun I J => (bs I J).add (ch I J),?_⟩
    · intro I J h
      by_cases e : b I J = 0
      · exact cd I J (fun f => h (by simp [e,f]))
      · exact bd I J e
    · intro I J x hx
      rw [(addD (boxOpen hv) bs ch).1 I J hx]
      change formDelBar b I J x + formDelBar c I J x = _
      rw [ce I J hx]
      exact add_sub_cancel _ _

theorem primitive : Expected.primitive := by
  intro n p q U V hu hv hc hs hq a hd ha hz
  exact solve V hv hc hq Finset.univ U hu (fun i => subset_closure.trans (hs i))
    (fun i _ => hs i) a hd ha hz (by intro k hk; simp at hk)

end FourVolumes.AN05.ProductPrimitive
