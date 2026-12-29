import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D03_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FastRemainder
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set MeasureTheory Real
open scoped NNReal
namespace FourVolumes.EQ01.D03_10
open DampedData PositiveOperators.Expected
open private mode from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedLimit
open private comparison difference from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D03_09
open private moment from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FastRemainder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (C : Calculus (H := H))

private lemma productGraph {f g : ℝ≥0 → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x y z : H} (h : (x,y) ∈ (C.integral g).graph)
    (k : (y,z) ∈ (C.integral f).graph) : (x,z) ∈ (C.integral (f*g)).graph := by
  obtain ⟨a,rfl,rfl⟩ := (C.integral g).mem_graph_iff.mp h
  obtain ⟨b,hb,rfl⟩ := (C.integral f).mem_graph_iff.mp k
  change (b : H) = C.integral g a at hb
  have d : C.integral g a ∈ (C.integral f).domain := hb ▸ b.property
  have e : b = ⟨_,d⟩ := Subtype.ext hb
  subst b
  exact LinearPMap.le_graph_of_le (C.product_le f g hf hg)
    ((OperatorDomainsSpec.productValue (C.integral f) (C.integral g)).mem_graph ⟨a, a.property,d⟩)

private lemma boundedGraph {f : ℝ≥0 → ℝ} (hf : IsBoundedMeasurable f) (x : H) :
    (x,C.bounded f x) ∈ (C.integral f).graph := by
  rw [C.bounded_agrees _ hf]
  exact ((C.bounded f).toLinearMap.toPMap ⊤).mem_graph ⟨x,Submodule.mem_top⟩


private lemma splitGraph {f g : ℝ≥0 → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x y z : H} (h : (x,y) ∈ (C.integral g).graph)
    (k : (x,z) ∈ (C.integral (f*g)).graph) : (y,z) ∈ (C.integral f).graph := by
  obtain ⟨a,rfl,rfl⟩ := (C.integral g).mem_graph_iff.mp h
  obtain ⟨b,hb,_⟩ := (C.integral (f*g)).mem_graph_iff.mp k
  have d : (a : H) ∈ (OperatorDomainsSpec.productValue (C.integral f) (C.integral g)).domain := by
    rw [C.product_domain _ _ hf hg]
    change (b : H) = (a : H) at hb
    exact ⟨a.property, hb ▸ b.property⟩
  have u := (C.integral f).mem_graph ⟨C.integral g a,d.choose_spec⟩
  have e := LinearPMap.mem_graph_snd_inj _ (productGraph C hf hg ((C.integral g).mem_graph a) u) k rfl
  change C.integral f ⟨C.integral g a,d.choose_spec⟩ = z at e
  rw [← e]
  exact u

private lemma diffB {f g : ℝ≥0 → ℝ} (hf : IsBoundedMeasurable f)
    (hg : IsBoundedMeasurable g) : IsBoundedMeasurable (f-g) := by
  obtain ⟨a,M,h⟩ := hf
  obtain ⟨b,N,k⟩ := hg
  exact ⟨a.sub b,M+N,fun s => (abs_sub _ _).trans (add_le_add (h s) (k s))⟩

private def E (t : ℝ) (s : ℝ≥0) := exp (-t*s)
private def K (t : ℝ) (s : ℝ≥0) := t*s*E t s

private lemma heatB {t : ℝ} (ht : 0 ≤ t) : IsBoundedMeasurable (E t) := by
  refine ⟨by unfold E; fun_prop,1,fun s => ?_⟩
  rw [E,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) s.property

private lemma slowBounds {t : ℝ} (ht : 0 ≤ t) :
    IsBoundedMeasurable (K t) ∧ ∀ s, |K t s| ≤ sqrt t * |root s| := by
  have m (s : ℝ≥0) : |K t s| ≤ 1 := by
    unfold K E
    rw [abs_of_nonneg (by positivity),neg_mul]
    exact moment _
  refine ⟨⟨by unfold K E; fun_prop,1,m⟩,fun s => ?_⟩
  rw [root,abs_of_nonneg (sqrt_nonneg _),← sqrt_mul ht]
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_sqrt (by positivity),sq]
  refine (mul_le_of_le_one_right (abs_nonneg _) (m s)).trans ?_
  unfold K E
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) s.property))

private lemma factor {ε : ℝ} (he : 0 < ε) (f b : ℝ≥0 → ℝ)
    (hf : Measurable f) (hb : IsBoundedMeasurable b)
    (h : ∀ s, |f s| ≤ 16 * (ε * s))
    (r : ∀ s, |f s - ε * s * b s| ≤ 256 * (ε * s * sqrt (ε * s))) :
    ∃ q, IsBoundedMeasurable q ∧ (ε • q) * coordinate = f ∧
      ∀ s, |(q - b) s| ≤ 256 * sqrt ε * |root s| := by
  let q := fun s : ℝ≥0 => if s = 0 then b s else f s / (ε * s)
  obtain ⟨mb,M,m⟩ := hb
  refine ⟨q,⟨mb.ite (measurableSet_singleton 0) (hf.div (measurable_const.mul
    measurable_subtype_coe)),max M 16,?_⟩,?_,?_⟩
  · intro s
    by_cases hs : s = 0
    · simpa [q,hs] using (m 0).trans (le_max_left M 16)
    have hp : 0 < ε * (s : ℝ) := mul_pos he (by exact_mod_cast pos_of_ne_zero hs)
    simp only [q,ite_eq_right hs,abs_div,abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr (h s)).trans (le_max_right M 16)
  · ext s
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,coordinate,q]
    split
    · subst s
      have u := h 0
      simp at u
      simp [u]
    · rename_i hs
      have hp : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      field_simp
  · intro s
    rw [Pi.sub_apply,root,abs_of_nonneg (sqrt_nonneg _),mul_assoc,← sqrt_mul he.le]
    by_cases hs : s = 0
    · simp [q,hs]
    have hp : 0 < ε * (s : ℝ) := mul_pos he (by exact_mod_cast pos_of_ne_zero hs)
    simp only [q,ite_eq_right hs,div_sub' hp.ne',abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    convert r s using 1
    ring_nf

private lemma slowGraph {t : ℝ} (ht : 0 < t) (a : H) :
    ∃ b, (C.bounded (E t) a,b) ∈ (C.integral coordinate).graph ∧
      C.bounded (K t) a = t • b := by
  have h := (slowBounds ht.le).1
  have eq : coordinate * E t = t⁻¹ • K t := by
    ext s
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,K,coordinate]
    field_simp
  have hb : IsBoundedMeasurable (coordinate * E t) := by
    rw [eq]
    obtain ⟨m,M,p⟩ := h
    refine ⟨measurable_const.mul m, |t⁻¹| * M,fun s => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (p s) (abs_nonneg _)
  refine ⟨_,splitGraph C measurable_subtype_coe (heatB ht.le).1
    (boundedGraph C (heatB ht.le) a) (boundedGraph C hb a),?_⟩
  rw [eq,C.bounded_smul _ _ h,smul_apply,smul_inv_smul₀ ht.ne']

private lemma modeErrors {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε)
    (x : H) (a y : V C) (ha : (x,inclusion C a) ∈ (C.integral coordinate).graph) :
    let T := C.bounded (E t)
    let L := exp (-t/ε)
    let F := fun s : ℝ≥0 => dampedF₀ (ε*s) (t/ε)
    let G := fun s : ℝ≥0 => dampedF₁ (ε*s) (t/ε)
    ∃ p q : H,
      C.bounded F x - T x = ε • (T (inclusion C a) - L • inclusion C a -
        C.bounded (K t) (inclusion C a) + p) ∧
      C.bounded G (inclusion C y) = T (inclusion C y) - L • inclusion C y + q ∧
      ‖p‖ ≤ 256 * sqrt ε * ‖gradient C a‖ ∧ ‖q‖ ≤ 256 * sqrt ε * ‖gradient C y‖ := by
  intro T L F G
  let l := fun _ : ℝ≥0 => L
  let B := E t - l
  let D := B - K t
  have hl : IsBoundedMeasurable l := ⟨measurable_const,|L|,fun _ => le_rfl⟩
  have hT := heatB ht
  have hB := diffB hT hl
  have hK := (slowBounds ht).1
  have hD := diffB hB hK
  have b (s : ℝ≥0) := dampedBounds (ε * s) (t/ε) (by positivity) (by positivity)
  have r (s : ℝ≥0) := fastRemainder (ε * s) (t/ε) (by positivity) (by positivity)
  have hf : IsBoundedMeasurable F :=
    ⟨by simpa [F,dampedF₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (mode ε t 0).measurable,1,fun s => (b s).2.2.1⟩
  have hg : IsBoundedMeasurable G :=
    ⟨by simpa [G,dampedF₁,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (mode ε t 1).measurable,16,fun s => (b s).2.1⟩
  have e (s : ℝ≥0) : -(ε * (s:ℝ)) * (t/ε) = -t * s := by field_simp
  have h : ∀ s, |(F - E t) s| ≤ 16 * (ε * s) := by
    intro s
    have v := (b s).1
    rw [e] at v
    exact v.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have er : ∀ s, |(F - E t) s - ε * s * D s| ≤ 256 * (ε * s * sqrt (ε * s)) := by
    intro s
    have v := (r s).2
    rw [e,← neg_div] at v
    refine le_trans (le_of_eq ?_) v
    congr 1
    simp only [D,B,l,L,K,E,F,Pi.sub_apply,F₀]
    field_simp
    ring
  obtain ⟨Q,hQ,eq,err⟩ := factor he _ D (diffB hf hT).1 hD h er
  have hs : IsBoundedMeasurable (ε • Q) := by
    obtain ⟨m,M,p⟩ := hQ
    refine ⟨measurable_const.mul m,|ε| * M,fun s => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (p s) (abs_nonneg _)
  have heq := productGraph C hs.1 (show Measurable coordinate from measurable_subtype_coe)
    ha (boundedGraph C hs _)
  rw [eq,C.bounded_smul _ _ hQ,smul_apply] at heq
  have ef := LinearPMap.mem_graph_snd_inj _ (boundedGraph C (diffB hf hT) x) heq rfl
  have el (w : H) : C.bounded l w = L • w := by
    have el' : l = L • (fun _ : ℝ≥0 => (1:ℝ)) := by ext; simp [l]
    rw [el',C.bounded_smul _ _ ⟨measurable_const,1,by simp⟩,C.bounded_one]
    rfl
  refine ⟨C.bounded (Q-D) (inclusion C a),C.bounded (G-B) (inclusion C y),?_,?_,?_,?_⟩
  · unfold T D B
    rw [difference C _ _ hf hT,ef,← difference C _ _ hQ hD,
      ← difference C _ _ hB hK,← difference C _ _ hT hl,el]
    abel
  · unfold T B
    rw [← difference C _ _ hg hB,← difference C _ _ hT hl,el]
    abel
  · exact comparison C _ root (diffB hQ hD) measurable_subtype_coe.sqrt
      (by positivity) err a.property
  · apply comparison C _ root (diffB hg hB) measurable_subtype_coe.sqrt
      (by positivity) _ y.property
    intro s
    have v := (r s).1
    rw [e,← neg_div,sqrt_mul he.le] at v
    simpa only [Pi.sub_apply,G,B,E,l,L,root,F₁,abs_of_nonneg (sqrt_nonneg _),
      sub_sub_eq_add_sub,sub_add_eq_add_sub,mul_assoc] using v

private lemma data (A : Operator ℝ H H) (hc : Realizes A C)
    (x : (threeHalves C).domain) :
    ∃ X a : V C, inclusion C X = (x : H) ∧
      ((x : H), inclusion C a) ∈ A.graph ∧ gradient C a = threeHalves C x := by
  have mc : Measurable coordinate := measurable_subtype_coe
  have mr : Measurable root := measurable_subtype_coe.sqrt
  have hx : (x : H) ∈ (C.integral coordinate).domain := by
    refine C.domain_bound _ _ mc (mc.mul mr) ⟨1,1,zero_le_one,zero_le_one,?_⟩ x.property
    intro s
    simp only [Pi.mul_apply,sq_abs,mul_pow,root,coordinate,one_mul]
    have hsqrt : (√(s : ℝ)) ^ 2 = (s : ℝ) := Real.sq_sqrt s.property
    rw [hsqrt]
    rcases le_total (s:ℝ) 1 with hs|hs
    · nlinarith [s.property,mul_nonneg (sq_nonneg (s:ℝ)) s.property]
    · nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (s:ℝ))]
  let a := C.integral coordinate ⟨x,hx⟩
  have ha : ((x : H),a) ∈ (C.integral coordinate).graph :=
    (C.integral coordinate).mem_graph ⟨x,hx⟩
  have h3 : ((x : H),threeHalves C x) ∈ (C.integral (root * coordinate)).graph := by
    rw [mul_comm]
    exact (threeHalves C).mem_graph x
  have h := splitGraph C mr mc ha h3
  rw [hc.2.1] at ha hx
  obtain ⟨X,e⟩ := (D03_09.dampedToHeat A hc.1).2 C hc |>.1 ⟨x,hx⟩
  exact ⟨X,⟨WithLp.toLp 1 (a,threeHalves C x),h⟩,e,ha,rfl⟩

omit [CompleteSpace H] in
private lemma combine {ε : ℝ} (he : 0 < ε) (a y p q : H)
    (hp : ‖p‖ ≤ 256 * sqrt ε * ‖a‖) (hq : ‖q‖ ≤ 256 * sqrt ε * ‖y‖) :
    ‖ε • (p+q)‖ ≤ 512 * (ε * sqrt ε) * (‖a‖ + ‖a+y‖) := by
  have hy : ‖y‖ ≤ ‖a+y‖ + ‖a‖ := by
    simpa using norm_sub_le (a+y) a
  rw [norm_smul,Real.norm_of_nonneg he.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hp (hq.trans (mul_le_mul_of_nonneg_left hy (by positivity))))) he.le).trans ?_
  linarith only [show 0 ≤ ε * sqrt ε * ‖a+y‖ by positivity]

omit [CompleteSpace H] in
private lemma assemble (T : H →L[ℝ] H) (ε L : ℝ) (x a y S p q : H) :
    ε • (T a - L • a - S + p) + T x + ε • (T y - L • y + q) =
      T x + ε • (T (a+y) - S - L • (a+y)) + ε • (p+q) := by
  simp only [map_add,smul_add,smul_sub]
  abel

theorem correction : Expected.correction := by
  intro H _ _ _ A C hc x y
  obtain ⟨X,a,hX,ha,ga⟩ := data C A hc x
  refine ⟨X,a+y,hX,?_,?_⟩
  · rw [map_add,add_sub_cancel_right]
    exact ha
  intro ε he u v sol t
  obtain ⟨w,_,_,_,uniq,formula,_⟩ := DampedLimit.limit C ε he X (inclusion C y)
  have ht := t.property
  have hform := formula t ht
  have hu : u t = w t := (uniq u v sol).1 ht
  erw [← hu,hX] at hform
  have heat : heatValue A t = C.bounded (E t) :=
    (SpectralHeat.realHeat A hc.1 C hc.2.1).2.2.1 t
  rw [← hc.2.1] at ha
  obtain ⟨p,q,ep,eq,hp,hq⟩ := modeErrors C ht he.1 x a y ha
  refine ⟨C.bounded (K t) (inclusion C a),ε • (p+q),?_,?_,?_,?_,?_⟩
  · intro h
    subst t
    have z : K 0 = (0:ℝ) • E 0 := by ext; simp [K]
    rw [NNReal.coe_zero,z,C.bounded_smul _ _ (heatB le_rfl),zero_smul]
    rfl
  · intro h
    obtain ⟨b,k,e⟩ := slowGraph C (show 0 < (t:ℝ) by exact_mod_cast h) (inclusion C a)
    rw [heat,← hc.2.1]
    refine ⟨_,b,?_,k,e⟩
    obtain ⟨z,hz,hw⟩ := (C.integral coordinate).mem_graph_iff.mp ha
    change (z : H) = (x : H) at hz
    change C.integral coordinate z = inclusion C a at hw
    rw [← hz,← hw]
    exact C.bounded_commutes coordinate _ measurable_subtype_coe (heatB ht) z
  · erw [← ga]
    exact comparison C _ root (slowBounds ht).1 measurable_subtype_coe.sqrt
      (sqrt_nonneg _) (slowBounds ht).2 a.property
  · erw [heat,hform,sub_eq_iff_eq_add.mp ep,eq]
    rw [map_add (DampedData.Expected.inclusionValue C)]
    exact assemble (C.bounded (E t)) ε (exp (-(t:ℝ)/ε)) x
      (inclusion C a) (inclusion C y) _ p q
  · erw [← ga,map_add]
    exact combine he.1 _ _ p q hp hq

private lemma heat_ne_zero {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ≠ 0) :
    C.bounded (E t) x ≠ 0 := by
  intro h
  have m : Measurable (E t)⁻¹ := (heatB ht).1.inv
  have e : (E t)⁻¹ * E t = fun _ => 1 := by
    ext s
    exact inv_mul_cancel₀ (exp_pos _).ne'
  have g := boundedGraph C (heatB ht) x
  rw [h] at g
  have k := productGraph C m (heatB ht).1 g ((C.integral (E t)⁻¹).graph.zero_mem :
    ((0:H),(0:H)) ∈ (C.integral (E t)⁻¹).graph)
  rw [e] at k
  have b := boundedGraph C (f := fun _ => 1) ⟨measurable_const,1,by simp⟩ x
  rw [C.bounded_one] at b
  exact hx (LinearPMap.mem_graph_snd_inj _ b k rfl)

theorem matchedIdentity : Expected.matchedIdentity := by
  intro H _ _ _
  let A := (ContinuousLinearMap.id ℝ H).toPMap ⊤
  have hA : NonnegativeSelfAdjointValue A := by
    have hd : Dense ((⊤ : Submodule ℝ H) : Set H) := by simp
    refine ⟨hd,?_,fun x => ?_⟩
    · unfold HilbertAdjointSpec.adjointValue A
      rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ hd,
        ContinuousLinearMap.adjoint_id]
    · exact real_inner_self_nonneg
  obtain ⟨C,hc⟩ := exists_realization A hA
  refine ⟨C,hc,fun x hx => ?_⟩
  have dom (z : H) : z ∈ (squareRoot C).domain := by
    have h : z ∈ (OperatorDomainsSpec.productValue (squareRoot C) (squareRoot C)).domain := by
      rw [hc.2.2.1]
      exact Submodule.mem_top
    exact h.choose
  refine ⟨?_,dom _,add_neg_cancel x,fun t ht => ?_⟩
  · have ha : (x,x) ∈ (C.integral coordinate).graph := by
      rw [hc.2.1]
      exact A.mem_graph ⟨x,Submodule.mem_top⟩
    have k := productGraph C (show Measurable root from measurable_subtype_coe.sqrt)
      (show Measurable coordinate from measurable_subtype_coe) ha
      ((squareRoot C).mem_graph ⟨x,dom x⟩)
    rw [mul_comm] at k
    obtain ⟨w,rfl,_⟩ := (threeHalves C).mem_graph_iff.mp k
    exact w.property
  · have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    rw [(SpectralHeat.realHeat A hA C hc.2.1).2.2.1 t]
    exact smul_ne_zero (neg_ne_zero.mpr ht'.ne') (heat_ne_zero C ht'.le hx)

end FourVolumes.EQ01.D03_10
