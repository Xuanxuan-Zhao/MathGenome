import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.Composition.Dyadic
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  (L : Coordinates n k y) (b : E y) {l : ℕ}
  (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
  (z : E x × E w)

private lemma ampCont : Continuous P.a := by
  obtain ⟨X,Y,_,hx,_,hy,hs⟩ := P.properSupport
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h : q ∈ tsupport P.a
  · exact P.rep.2.2.2.1.1.1.continuousOn.continuousAt
      (((rectangle U V).isOpen.prod isOpen_univ).mem_nhds
        (show q ∈ (rectangle U V : Set _) ×ˢ Set.univ from
          ⟨⟨hx (hs h).1.1,hy (hs h).1.2⟩,trivial⟩))
  exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

private lemma phaseAE :
    ∀ᵐ θ : E n, ∀ u, P.a (u,θ) ≠ 0 →
      P.Ω.indicator P.φ (u,θ) = (if n = 0 then 0 else P.φ (u,θ)) := by
  have hp := P.rep.2.1.1.1
  by_cases hn : n = 0
  · subst n
    refine Eventually.of_forall fun θ u _ => ?_
    rw [Set.indicator_of_notMem (fun h => (hp.2 (u,θ) h).1 (Subsingleton.elim _ _)),ite_eq_left rfl]
  have : NeZero n := ⟨hn⟩
  filter_upwards [show ∀ᵐ θ : E n, θ ≠ 0 by simp [ae_iff]] with θ ht
  intro u ha
  obtain ⟨K,_,hs,hk⟩ := P.rep.2.2.1
  have he := (hp.2 _ (hs (hk (u,θ) (subset_tsupport _ ha) ht))).2 ‖θ‖
    (norm_pos_iff.mpr ht)
  rw [ite_eq_right hn,Set.indicator_of_mem]
  simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using he

private lemma phaseMeas : Measurable (P.Ω.indicator P.φ) := by
  classical
  exact P.rep.2.1.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
    P.rep.2.1.1.1.1.measurableSet

private def term (H : Block n k y → ℂ) (A : E n → ℂ) (B : E k → ℂ)
    (u : Block n k y) :=
  Complex.exp (Complex.I * ↑((if n = 0 then 0 else P.φ ((z.1,u.2.2),u.1)) +
    (if k = 0 then 0 else Q.φ ((u.2.2,z.2),u.2.1)))) *
    P.a ((z.1,u.2.2),u.1) * Q.a ((u.2.2,z.2),u.2.1) * H u * A u.1 * B u.2.1

private def Good {d : ℕ} (f : E d → ℂ) := Continuous f ∧ HasCompactSupport f

private lemma termInt {H : Block n k y → ℂ} {A : E n → ℂ} {B : E k → ℂ}
    (hh : Continuous H) (ha : Good A) (hb : Good B) :
    Integrable (term P Q z H A B) := by
  let f := fun u : Block n k y => ((z.1,u.2.2),u.1)
  let g := fun u : Block n k y => ((u.2.2,z.2),u.2.1)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  let R := fun u => P.a (f u) * Q.a (g u) * H u * A u.1 * B u.2.1
  have hc : Continuous R := ((((ampCont P).comp hf).mul ((ampCont Q).comp hg)).mul
    hh |>.mul (ha.1.comp continuous_fst)).mul (hb.1.comp continuous_snd.fst)
  obtain ⟨X,Y,_,_,hy,_,hs⟩ := P.properSupport
  have hk : HasCompactSupport R := by
    apply HasCompactSupport.of_support_subset_isCompact (ha.2.prod (hb.2.prod hy))
    intro u hu
    change P.a (f u) * Q.a (g u) * H u * A u.1 * B u.2.1 ≠ 0 at hu
    have h := left_ne_zero_of_mul hu
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul hu),
      (hs (subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul h))))).1.2⟩
  let D := fun u => Complex.exp (Complex.I * ↑(P.Ω.indicator P.φ (f u) +
    Q.Ω.indicator Q.φ (g u)))
  have hm : Measurable D := by
    have h₁ := phaseMeas P
    have h₂ := phaseMeas Q
    unfold D
    fun_prop
  have hr := hc.integrable_of_hasCompactSupport hk (μ := volume)
  have hi : Integrable (fun u => D u * R u) :=
    hr.mono (hm.aestronglyMeasurable.mul hr.aestronglyMeasurable)
      (Eventually.of_forall fun u => by simp [D,Complex.norm_exp])
  apply hi.congr
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (E k × E y)))).ae
    (phaseAE P)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n)))).ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (E y)))).ae (phaseAE Q))
  filter_upwards [h₁,h₂] with u hp hq
  by_cases a : P.a (f u) = 0
  · simp [R,term,f,g] at a ⊢
    simp [a]
  by_cases c : Q.a (g u) = 0
  · simp [R,term,f,g] at c ⊢
    simp [c]
  unfold D
  rw [hp _ a,hq _ c]
  simp [R,term,f,g,mul_assoc]

private lemma ordered {F : Block n k y → ℂ}
    (hi : Integrable F (volume.prod (volume.prod volume))) :
    (∫ u, F u) = ∫ θ, ∫ η, ∫ t, F (θ,η,t) := by
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with θ hθ
  exact integral_prod _ hθ

private lemma middleFirst {F : Block n k y → ℂ} (hi : Integrable F) :
    (∫ u, F u) = ∫ t, ∫ θ, ∫ η, F (θ,η,t) := by
  have h : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (E n × E k) × E y ≃ᵐ Block n k y) :=
    volume_preserving_prodAssoc
  have hj : Integrable (fun p : (E n × E k) × E y => F (p.1.1,p.1.2,p.2))
      ((volume.prod volume).prod volume) := h.integrable_comp_of_integrable hi
  rw [← h.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding F]
  exact (integral_prod_symm _ hj).trans (integral_congr_ae
    (hj.prod_left_ae.mono fun _ ht => integral_prod _ ht))

private def part (a : Fin l) (u : Block n k y) :=
  let q := L.symm (Matching.encode b u)
  χ q * ψ a (z,q)

private def rest (u : Block n k y) := 1 - ∑ a, part L b χ ψ z a u

variable {S : Set (Point x w n k y)} {e : ℕ} {Λ : Set (Cot (E x × E w))}

private lemma partCont (hc : SymbolCutoff χ) (hw : ∀ i, Window S (ψ i)) (a) :
    Continuous (part L b χ ψ z a) := by
  have hh : Continuous (fun q => χ q * ψ a (z,q)) := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases h : q = 0
    · subst q
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hc.2.1] with u hu
      simp [hu]
    have hp := (hw a).2.1.continuousOn.continuousAt
      ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (show (z,q) ∈ {r : Point x w n k y | r.2 ≠ 0} from h))
    exact hc.1.continuous.continuousAt.mul (hp.comp (continuousAt_const.prodMk
      continuousAt_id))
  apply hh.comp (L.symm.continuous.comp (show Continuous (Matching.encode b :
    Block n k y → Block n k y) by unfold Matching.encode radius; fun_prop))

private lemma dims (h : Data P Q L b S e Λ) (hc : SymbolCutoff χ)
    (hw : ∀ i, Window S (ψ i)) (a) (u : Block n k y)
    (hu : part L b χ ψ z a u ≠ 0) : n ≠ 0 ∧ k ≠ 0 := by
  let q := L.symm (Matching.encode b u)
  change χ q * ψ a (z,q) ≠ 0 at hu
  have hq : q ≠ 0 := fun he => left_ne_zero_of_mul hu (he.symm ▸ hc.2.1.self_of_nhds)
  obtain ⟨K,_,hs,hk⟩ := (hw a).1
  have legs := h.legs _ (hs (hk (z,q) (subset_tsupport _ (right_ne_zero_of_mul hu)) hq))
  have hn := (P.rep.2.1.1.1.2 _ legs.1).1
  have hm := (Q.rep.2.1.1.1.2 _ legs.2).1
  constructor
  · intro he
    subst n
    exact hn (Subsingleton.elim _ _)
  · intro he
    subst k
    exact hm (Subsingleton.elim _ _)

private lemma goodZoom {d} {α : E d → ℂ} (h : FrequencyCutoff α) (i) :
    Good (zoom α i) := by
  have hs : 0 < scale i := by unfold scale; positivity
  exact ⟨h.1.continuous.comp (show Continuous (fun u : E d => scale i • u) by fun_prop),
    h.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 _ hs.ne'))⟩

private lemma goodInc {d} {α : E d → ℂ} (h : FrequencyCutoff α) (i) :
    Good (increment (zoom α) i) := by
  cases i with
  | zero => exact goodZoom h 0
  | succ i => exact ⟨(goodZoom h (i+1)).1.sub (goodZoom h i).1,
      (goodZoom h (i+1)).2.sub (goodZoom h i).2⟩

private def mass (H : Block n k y → ℂ) (A : E n → ℂ) (B : E k → ℂ) :=
  phaseFactor (x+w) (n+k+y) * ∫ u, term P Q z H A B u

variable {α : E n → ℂ} {β : E k → ℂ}

private lemma fullMass (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (i j) :
    (∫ t, FioLimits.cut P α (scale i) (z.1,t) * FioLimits.cut Q β (scale j) (t,z.2)) =
    mass P Q z (fun _ => 1) (zoom α i) (zoom β j) := by
  unfold mass
  rw [middleFirst (termInt P Q z (continuous_const (y := (1 : ℂ)))
    (goodZoom ha i) (goodZoom hb j))]
  unfold FioLimits.cut phaseCutoffKernel
  simp only [Module.finrank_prod,E,finrank_euclideanSpace,Fintype.card_fin,euclideanVolume]
  rw [← (Matching.normalization x y w n k P.order Q.order).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_mul_mul_comm,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  simp only [term,zoom,ite_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

private lemma complementMass (h : Data P Q L b S e Λ) (hc : SymbolCutoff χ)
    (hw : ∀ i, Window S (ψ i)) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (i j) :
    complement P Q L b χ ψ α β i j z =
    mass P Q z (rest L b χ ψ z) (zoom α i) (zoom β j) := by
  let T := term P Q z
  let A := zoom α i
  let B := zoom β j
  let W := part L b χ ψ z
  have hi (a) : Integrable (T (W a) A B) :=
    termInt P Q z (partCont L b χ ψ z hc hw a) (goodZoom ha i) (goodZoom hb j)
  have ho : Integrable (T (fun _ => 1) A B) :=
    termInt P Q z continuous_const (goodZoom ha i) (goodZoom hb j)
  have he : term P Q z (rest L b χ ψ z) A B =
      fun u => T (fun _ => 1) A B u - ∑ a, T (W a) A B u := by
    funext u
    simp only [T,W,term,rest,← Finset.sum_mul,← Finset.mul_sum]
    ring
  unfold complement
  rw [fullMass P Q z ha hb]
  unfold mass
  rw [he,integral_sub ho (integrable_finsetSum _ (fun a _ => hi a)),
    integral_finsetSum _ (fun a _ => hi a),mul_sub,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ordered (hi a)]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  apply integral_congr_ae
  filter_upwards with η
  apply integral_congr_ae
  filter_upwards with t
  by_cases hu : W a (θ,η,t) = 0
  · simp only [W,part] at hu
    simp [T,W,term,part,hu]
  obtain ⟨hn,hk⟩ := dims P Q L b χ ψ z h hc hw a _ hu
  simp only [T,W,term,part,A,B,ite_eq_right hn,ite_eq_right hk]
  ring

private lemma incRight {H : Block n k y → ℂ} {A : E n → ℂ} (hh : Continuous H)
    (ha : Good A) (hb : FrequencyCutoff β) (j) :
    increment (fun m z => mass P Q z H A (zoom β m)) j z =
      mass P Q z H A (increment (zoom β) j) := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [increment,Pi.sub_apply,mass]
    rw [← mul_sub,← integral_sub (termInt P Q z hh ha (goodZoom hb (j+1)))
      (termInt P Q z hh ha (goodZoom hb j))]
    simp only [term,Pi.sub_apply,mul_sub]

private lemma incLeft {H : Block n k y → ℂ} {B : E k → ℂ} (hh : Continuous H)
    (ha : FrequencyCutoff α) (hb : Good B) (i) :
    increment (fun m z => mass P Q z H (zoom α m) B) i z =
      mass P Q z H (increment (zoom α) i) B := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [increment,Pi.sub_apply,mass]
    rw [← mul_sub,← integral_sub (termInt P Q z hh (goodZoom ha (i+1)) hb)
      (termInt P Q z hh (goodZoom ha i) hb)]
    simp only [term,Pi.sub_apply,mul_sub,sub_mul]

private lemma incEval {X : Type} (g : ℕ → X → ℂ) (x : X) (j) :
    increment g j x = increment (fun m (_ : X) => g m x) j x := by
  cases j <;> rfl

theorem block_eq_bandIntegral : Expected.identity := by
  intro x y w n k U V W P Q L b S e Λ h l ψ hw _ α β χ ha hb hc p
  funext z
  let H := rest L b χ ψ z
  have hh : Continuous H := continuous_const.sub
    (continuous_finsetSum _ fun a _ => partCont L b χ ψ z hc hw a)
  have he (m) : increment (complement P Q L b χ ψ α β m) p.2 z =
      mass P Q z H (zoom α m) (increment (zoom β) p.2) := by
    rw [incEval,← incRight P Q z hh (goodZoom ha m) hb,incEval
      (fun j z => mass P Q z H (zoom α m) (zoom β j))]
    simp only [complementMass P Q L b χ ψ z h hc hw ha hb,H]
  unfold block
  rw [incEval]
  simp only [he]
  rw [← incEval (fun i z => mass P Q z H (zoom α i) (increment (zoom β) p.2)),
    incLeft P Q z hh ha (goodInc hb p.2)]
  unfold mass
  rw [ordered (termInt P Q z hh (goodInc ha p.1) (goodInc hb p.2))]
  simp only [term,H,rest,part,bandIntegral,Finset.mul_sum]

end JointExpansions.AN19.Composition.Dyadic
