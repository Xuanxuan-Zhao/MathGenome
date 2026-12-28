import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateAS
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CyclicForms

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne Filter
open private transport_lt transport_eq immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private dense_hensel immSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
open private near finite_gamma finite_mult val_pow expansion indices term recover_root from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor

universe u
variable {K F L : Type u} [Field K] [Field F] [Field L] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F} {x : F}

namespace ASReduction
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p] [IsAlgClosed K]

/-- A coefficient function whose sufficiently high Frobenius power is polynomial. -/
def Radical (a : K → K) : Prop :=
  ∃ (n : ℕ) (f : K[X]), ∀ c, a c ^ (p ^ n) = f.eval c

omit [IsAlgClosed K] in
theorem radical_add {a b : K → K} (ha : Radical p a) (hb : Radical p b) :
    Radical p (fun c => a c + b c) := by
  obtain ⟨n,f,hf⟩ := ha
  obtain ⟨m,g,hg⟩ := hb
  refine ⟨n+m,f^(p^m) + g^(p^n),fun c => ?_⟩
  rw [add_pow_char_pow,eval_add,eval_pow,eval_pow,← hf,← hg,← pow_mul,← pow_mul,
    mul_comm (p^m),pow_add]

omit [CharP K p] in
include hp in
theorem reduce_term (a : K → K) (ha : Radical p a) (i : ℕ) (hi : 0 < i)
    (x : F) [CharP F p] :
    ∃ (j : ℕ) (b : K → K), 0 < j ∧ ¬ p ∣ j ∧ Radical p b ∧
      ∀ c : K, ∃ d : F, algebraMap K F (a c) * (x - algebraMap K F c)^i =
        algebraMap K F (b c) * (x - algebraMap K F c)^j + (d^p - d) := by
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    by_cases h : p ∣ i
    · obtain ⟨j,rfl⟩ := h
      have hj : 0 < j := Nat.pos_of_mul_pos_left hi
      have lt : j < p*j := by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hj
      choose b hb using fun c => IsAlgClosed.exists_pow_nat_eq (a c) hp.out.pos
      have hr : Radical p b := by
        obtain ⟨n,f,hf⟩ := ha
        exact ⟨n+1,f,fun c => by rw [pow_succ',pow_mul,hb,hf]⟩
      obtain ⟨k,e,hk,he,hr',hs⟩ := ih j lt b hr hj
      refine ⟨k,e,hk,he,hr',fun c => ?_⟩
      obtain ⟨d,hd⟩ := hs c
      let t := algebraMap K F (b c) * (x - algebraMap K F c)^j
      refine ⟨t+d,?_⟩
      rw [← hb,map_pow,mul_comm p j,pow_mul,← mul_pow,add_pow_char]
      change t = _ at hd
      change t^p = _
      rw [hd]
      ring
    · exact ⟨i,a,hi,h,ha,fun c => ⟨0,by simp [zero_pow hp.out.ne_zero]⟩⟩

-- Collect equal exponents by polynomial addition, preserving the radical property.
theorem reduce_sum [CharP F p] (x : F) (f : K[X]) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < i) :
    ∃ (g : K → K[X]) (t : Finset ℕ),
      (∀ i ∈ t, 0 < i ∧ ¬ p ∣ i) ∧
      (∀ i, Radical p (fun c => (g c).coeff i)) ∧
      (∀ c, (g c).support ⊆ t) ∧
      ∀ c : K, ∃ d : F, ∑ i ∈ s, term x f c i =
        aeval (x - algebraMap K F c) (g c) + (d^p - d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,∅,by simp,fun i => ⟨0,0,by simp⟩,by simp,
      fun c => ⟨0,by simp [zero_pow hp.out.ne_zero]⟩⟩
  | @insert i s hi ih =>
    obtain ⟨g,t,ht,hg,hsu,he⟩ := ih (fun j hj => hs j (by simp [hj]))
    obtain ⟨j,b,hj,hp',hb,hd⟩ := reduce_term p (fun c => (hasseDeriv i f).eval c)
      ⟨0,hasseDeriv i f,by simp⟩ i (hs i (by simp)) x
    refine ⟨fun c => C (b c) * X^j + g c,insert j t,?_,?_,?_,?_⟩
    · simpa using And.intro (And.intro hj hp') ht
    · intro k
      refine radical_add p (a := fun c => (C (b c) * X^j).coeff k) ?_ (hg k)
      by_cases h : j = k
      · subst k
        simpa [coeff_C_mul_X_pow] using hb
      · exact ⟨0,0,by simp [Ne.symm h]⟩
    · intro c k hk
      by_contra h
      simp only [Finset.mem_insert,not_or] at h
      exact (mem_support_iff.mp hk) (by
        rw [coeff_add,coeff_C_mul_X_pow,ite_eq_right h.1,zero_add]
        exact notMem_support_iff.mp (fun e => h.2 (hsu c e)))
    · intro c
      obtain ⟨d,ed⟩ := hd c
      obtain ⟨a,ea⟩ := he c
      refine ⟨d+a,?_⟩
      rw [Finset.sum_insert hi,ea,show term x f c i = _ from ed,map_add,map_mul,
        aeval_C,map_pow,aeval_X,add_pow_char]
      ring

open private eq_of_better from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor

omit [IsAlgClosed K] in
theorem immediate_base (hr : IsRankOne (Gamma A)) (hi : ImmediateIntermediate A B K⟮x⟯)
    (hh : GeneratedHensel B K x) :
    ∃ h : IsValuedEmbedding A B (algebraMap K F), Immediate h := by
  obtain ⟨k,hk⟩ := hi
  have h : IsValuedEmbedding A B (algebraMap K F) := embedding_comp k hh.2.1
  refine ⟨h,immediate_of_ratio h ?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := dense_hensel (immediate_rank k hk hr) hh y y hy
  have ez := eq_of_better hz
  have zn : (z : F) ≠ 0 := by
    change value B (z : F) = _ at ez
    intro e
    rw [e,value_zero] at ez
    exact hy ((value_eq_top_iff B y).mp ez.symm)
  obtain ⟨a,ha⟩ := (immediate_criterion h K⟮x⟯).mp ⟨k,hk⟩ z z.property zn
  change value B (z : F) = _ at ez
  rw [ez] at ha
  have ht : value B y < value B (y - algebraMap K F a) := by
    simpa using (lt_min hz ha).trans_le
      (value_add_ge B (y - (z : F)) (z - algebraMap K F a))
  have hn : algebraMap K F a ≠ 0 := by
    intro e
    rw [e,sub_zero] at ht
    exact ht.false
  refine ⟨a, fun e => hn (by rw [e,map_zero]), ?_⟩
  rw [div_sub_one hn, value_div, eq_of_better ht, LinearOrderedAddCommGroupWithTop.sub_pos]
  exact Or.inl ht

variable {h : IsValuedEmbedding A B (algebraMap K F)}

omit [IsAlgClosed K] in
theorem near_nonempty (hi : Immediate h) (hx : Transcendental K x) :
    (near K B x).NeBot := by
  refine ⟨fun e => ?_⟩
  have hm : (∅ : Set K) ∈ near K B x := by rw [e]; simp
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := immediate_improve h hi (x - algebraMap K F a)
    (mt (value_eq_top_iff B _).mpr (finite_gamma hx a))
  rw [sub_sub,← map_add] at hb
  exact ha (a+b) hb

omit [CharP K p] in
theorem stable (hi : Immediate h) (hx : Transcendental K x) {a : K → K}
    (ha : Radical p a) :
    ∃ v, ∀ᶠ c in near K B x, value B (algebraMap K F (a c)) = v := by
  obtain ⟨n,f,hf⟩ := ha
  have hm : AlgebraicallyMaximal A := by
    intro M _ _ W k ha _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have he : ∀ᶠ c in near K B x, value B (algebraMap K F (a c) ^ (p^n)) =
      value B (aeval x f) := by
    simp only [← map_pow,hf]
    by_cases e : f = 0
    · simp [e]
    exact (show ∀ᶠ c in near K B x, _ from close_polynomial h hm hi x hx f e).mono
      (fun c hc => hc.1)
  have := near_nonempty hi hx
  obtain ⟨d,hd⟩ := he.exists
  refine ⟨value B (algebraMap K F (a d)),he.mono fun c hc => ?_⟩
  have e := hc.trans hd.symm
  rw [le_antisymm_iff,value_le_iff,value_le_iff,← le_antisymm_iff,map_pow,map_pow,
    pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero)] at e
  rw [le_antisymm_iff,value_le_iff,value_le_iff,e]
  exact ⟨le_rfl,le_rfl⟩

omit [IsAlgClosed K] in
theorem separate (hx : Transcendental K x) (v w : WithTop (Gamma B)) (hw : w ≠ ⊤)
    {i j : ℕ} (hij : i < j) :
    ∀ᶠ c in near K B x, v + i • value B (x - algebraMap K F c) ≠
      w + j • value B (x - algebraMap K F c) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  suffices ∀ᶠ c in near K B x, v ≠ w + k • value B (x - algebraMap K F c) by
    filter_upwards [this] with c hc
    rw [add_nsmul,add_comm (i • _),← add_assoc,Ne,
      WithTop.add_right_inj (finite_mult (finite_gamma hx c) i)]
    exact hc
  by_cases he : ∃ a : K, v = w + k • value B (x - algebraMap K F a)
  · obtain ⟨a,rfl⟩ := he
    refine ⟨a,fun c hc => ne_of_lt ((add_lt_add_iff_right_of_ne_top hw).mpr ?_)⟩
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (finite_gamma (B := B) hx a)
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (finite_gamma (B := B) hx c)
    rw [← hu,← ht,← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_lt_coe]
    rw [← hu,← ht,WithTop.coe_lt_coe] at hc
    exact nsmul_lt_nsmul_right (by omega) hc
  exact Eventually.of_forall (not_exists.mp he)

omit [IsAlgClosed K] in
theorem scale_coeff (g : K[X]) (a : K) (i : ℕ) :
    (g.comp (C a * X)).coeff i = g.coeff i * a^i := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,add_mul]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

omit [CharP K p] in
theorem choose_center (hi : Immediate h) (hx : Transcendental K x)
    (g : K → K[X]) (t : Finset ℕ) (hg : ∀ i, Radical p (fun c => (g c).coeff i))
    (hs : ∀ c, (g c).support ⊆ t) :
    ∃ c a : K, value B (algebraMap K F a) = value B (x - algebraMap K F c) ∧
      ∀ i ∈ (g c).support, ∀ j ∈ (g c).support, i < j →
        value A ((g c).coeff i * a^i) ≠ value A ((g c).coeff j * a^j) := by
  choose v hv using fun i => stable p hi hx (hg i)
  have ev : ∀ᶠ c in near K B x, ∀ i ∈ t, ∀ j ∈ t, i < j → v j ≠ ⊤ →
      v i + i • value B (x - algebraMap K F c) ≠ v j + j • value B (x - algebraMap K F c) := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    by_cases hij : i < j ∧ v j ≠ ⊤
    · exact (separate hx (v i) (v j) hij.2 hij.1).mono fun _ hc _ _ => hc
    exact Eventually.of_forall fun _ l e => False.elim (hij ⟨l,e⟩)
  have := near_nonempty hi hx
  obtain ⟨c,hc,he⟩ := (ev.and (t.eventually_all.mpr fun i _ => hv i)).exists
  obtain ⟨a,ha⟩ := immediate_improve h hi (x - algebraMap K F c)
    (mt (value_eq_top_iff B _).mpr (finite_gamma hx c))
  have ea := eq_of_better ha
  refine ⟨c,a,ea,fun i ii j jj ij => ?_⟩
  have ti := hs c ii
  have tj := hs c jj
  have hn : v j ≠ ⊤ := by
    rw [Ne,← he j tj,value_eq_top_iff,map_eq_zero_iff _ (algebraMap K F).injective]
    exact mem_support_iff.mp jj
  rw [Ne,← transport_eq h,map_mul,map_mul,map_pow,map_pow,value_mul,value_mul,
    val_pow,val_pow,ea,he i ti,he j tj]
  exact hc i ti j tj ij hn

theorem positive (hh : Henselian B) {b : F} (hb : 0 < value B b) :
    ∃ a : F, a^p - a = b := by
  let d : B := ⟨b,(mem_iff_value_nonneg B b).mpr hb.le⟩
  have hd : IsLocalRing.residue B d = 0 :=
    (IsLocalRing.residue_eq_zero_iff d).mpr ((mem_maximalIdeal_iff_value_pos B d).mpr hb)
  obtain ⟨a,_,ha⟩ := hh (X^p-X-C d) 0
    (by simp [hd,zero_pow hp.out.ne_zero])
    (by simp [derivative_X_pow,zero_pow (show p-1 ≠ 0 by have := hp.out.one_lt; omega)])
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at ha
  exact ⟨a,by simpa using congrArg (fun z : B => (z : F)) ha⟩

omit [CharP K p] in
theorem constant (b : K) : ∃ a : K, a^p - a = b := by
  have hd : (X ^ p - X : K[X]).degree = p := by
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X,degree_X_pow]
    exact_mod_cast hp.out.one_lt
  obtain ⟨a,ha⟩ := IsAlgClosed.eval_surjective (p := (X^p-X : K[X]))
    (by rw [natDegree_eq_of_degree_eq_some hd]; exact hp.out.ne_zero) b
  exact ⟨a,by simpa using ha⟩

theorem reduce [CharP F p] (hr : IsRankOne (Gamma A)) (hi : Immediate h)
    (hx : Transcendental K x) (hh : GeneratedHensel B K x) (b : F) :
    ∃ (c a : K) (g : K[X]) (d : F),
      value B (algebraMap K F a) = value B (x - algebraMap K F c) ∧
      b = aeval ((x - algebraMap K F c) / algebraMap K F a) g + (d^p - d) ∧
      (∀ i ∈ g.support, 0 < i ∧ ¬ p ∣ i) ∧
      ∀ i ∈ g.support, ∀ j ∈ g.support, i < j →
        value A (g.coeff i) ≠ value A (g.coeff j) := by
  obtain ⟨f,hf⟩ := polynomial_density h hi hr x hh b 1 one_ne_zero
  rw [value_one] at hf
  obtain ⟨u,hu⟩ := positive p hh.2.2.1 hf
  obtain ⟨g,t,ht,hg,hs,he⟩ := reduce_sum p x f (indices f)
    (fun i hi => Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)
  obtain ⟨c,a,ea,hd⟩ := choose_center p hi hx g t hg hs
  have hn : algebraMap K F a ≠ 0 := mt (value_eq_top_iff B _).mpr (ea ▸ finite_gamma hx c)
  obtain ⟨v,hv⟩ := constant p (f.eval c)
  obtain ⟨d,ed⟩ := he c
  rw [← expansion] at ed
  let G := (g c).comp (C a * X)
  have sub : G.support ⊆ (g c).support := by
    intro i hi
    rw [mem_support_iff] at hi ⊢
    exact fun e => hi (by unfold G; rw [scale_coeff,e,zero_mul])
  refine ⟨c,a,G,u + algebraMap K F v + d,ea,?_,fun i hi => ht i (hs c (sub hi)),?_⟩
  · unfold G
    rw [aeval_comp,map_mul,aeval_C,aeval_X,mul_div_cancel₀ _ hn,add_pow_char,add_pow_char]
    have ev := congrArg (algebraMap K F) hv
    rw [map_sub,map_pow] at ev
    linear_combination -hu + ed - ev
  · intro i ii j jj ij
    unfold G
    rw [scale_coeff,scale_coeff]
    exact hd i (sub ii) j (sub jj) ij

open private henselian_of_closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData

-- Embed a universal henselization into L. Its image is henselian, so minimality makes the embedding onto.
theorem minimal_hensel {E : Type u} [Field E] [Algebra E L]
    {V : ValuationSubring L} (hh : Henselian V)
    (hm : ∀ N : IntermediateField E L, Henselian (V.comap (algebraMap N L)) → N = ⊤) :
    IsHenselization.{u,u,u} (V.comap (algebraMap E L)) V := by
  let A := V.comap (algebraMap E L)
  have hv : IsValuedEmbedding A V (algebraMap E L) := extends_iff_comap.mpr rfl
  obtain ⟨W,hw⟩ := exists_extension A (algebraMap E (AlgebraicClosure E))
  obtain ⟨H,⟨_,hH⟩,_⟩ := henselization_exists.{u,u,u} hw
  let D := W.comap (algebraMap H (AlgebraicClosure E))
  obtain ⟨e,⟨he,ec⟩,_⟩ := hH.extend_unique hh hv
  let N : IntermediateField E L := e.fieldRange.toIntermediateField
    (fun a => ⟨algebraMap E H a,DFunLike.congr_fun ec a⟩)
  let j : N ≃+* H := e.rangeRestrictFieldEquiv.symm
  have ej (a : N) : e (j a) = a := e.rangeRestrictFieldEquiv_apply_symm_apply a
  have hj : IsValuedEmbedding (V.comap (algebraMap N L)) D j.toRingHom := by
    intro a b
    change _ ↔ Divides D (j a) (j b)
    rw [he,ej,ej]
    exact (show IsValuedEmbedding (V.comap (algebraMap N L)) V (algebraMap N L)
      from extends_iff_comap.mpr rfl) a b
  have en := hm N (henselian_of_closed hj hH.2.2.1 (fun _ _ y _ => j.surjective y))
  have es : Function.Surjective e := fun y => show y ∈ N from en.symm ▸ mem_top
  let r := RingEquiv.ofBijective e ⟨e.injective,es⟩
  have er (y : L) : e (r.symm y) = y := r.apply_symm_apply y
  have re (a : H) : r.symm (e a) = a := r.symm_apply_apply a
  have hr : IsValuedEmbedding V D r.symm.toRingHom := by
    intro a b
    change _ ↔ Divides D (r.symm a) (r.symm b)
    rw [he,er,er]
  refine ⟨?_,hv,hh,?_⟩
  · let f : H →ₐ[E] L := { e with commutes' := fun a => DFunLike.congr_fun ec a }
    have := hH.1
    exact ⟨fun y => by
      obtain ⟨a,rfl⟩ := es y
      obtain ⟨q,hq,eq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) a
      exact ⟨q,hq,by change aeval (f a) q = 0; rw [aeval_algHom_apply,eq,map_zero]⟩⟩
  intro T _ C hc f hf
  obtain ⟨g,⟨hg,eg⟩,ug⟩ := hH.extend_unique hc hf
  refine ⟨g.comp r.symm.toRingHom,⟨embedding_comp hr hg,?_⟩,?_⟩
  · ext a
    change g (r.symm (algebraMap E L a)) = _
    rw [← show e (algebraMap E H a) = _ from DFunLike.congr_fun ec a,re]
    exact DFunLike.congr_fun eg a
  · rintro k ⟨hk,ek⟩
    have eq := ug (k.comp e) ⟨embedding_comp he hk,by rw [RingHom.comp_assoc,ec,ek]⟩
    ext y
    change k y = g (r.symm y)
    rw [← eq,RingHom.comp_apply,er]

variable [Algebra F L] [Algebra K L] [IsScalarTower K F L] {V : ValuationSubring L}

omit [IsAlgClosed K] in
theorem mapped_immediate (hi : Immediate h) (k : IsValuedEmbedding B V (algebraMap F L))
    (y : F) : ImmediateIntermediate A V K⟮algebraMap F L y⟯ := by
  have e : IsValuedEmbedding A V (algebraMap K L) := by
    rw [IsScalarTower.algebraMap_eq K F L]
    exact embedding_comp h k
  apply (immediate_criterion e _).mpr
  have sub : K⟮algebraMap F L y⟯.toSubfield ≤ (algebraMap F L).fieldRange := by
    apply adjoin_le_subfield
    · rintro _ ⟨a,rfl⟩
      exact ⟨algebraMap K F a,(IsScalarTower.algebraMap_apply K F L a).symm⟩
    · exact Set.singleton_subset_iff.mpr ⟨y,rfl⟩
  intro z hz hn
  obtain ⟨w,rfl⟩ := sub hz
  obtain ⟨a,ha⟩ := immediate_improve h hi w (fun e => hn (by rw [e,map_zero]))
  refine ⟨a,?_⟩
  rw [IsScalarTower.algebraMap_apply K F L,← map_sub,transport_lt k]
  exact ha

omit [IsAlgClosed K] in
theorem contain_hensel (hh : GeneratedHensel B K x)
    (k : IsValuedEmbedding B V (algebraMap F L)) (hv : Henselian V)
    (M : IntermediateField K L) (hm : Henselian (V.comap (algebraMap M L)))
    (hx : algebraMap F L x ∈ M) : ∀ y : F, algebraMap F L y ∈ M := by
  have sub : K⟮x⟯ ≤ M.comap (IsScalarTower.toAlgHom K F L) :=
    adjoin_simple_le_iff.mpr hx
  let f : K⟮x⟯ →+* M := ((algebraMap F L).comp (algebraMap K⟮x⟯ F)).codRestrict M
    (fun a => sub a.property)
  have j : IsValuedEmbedding (V.comap (algebraMap M L)) V (algebraMap M L) :=
    extends_iff_comap.mpr rfl
  have hf : IsValuedEmbedding (B.comap (algebraMap K⟮x⟯ F)) (V.comap (algebraMap M L)) f :=
    fun a b => ((embedding_comp hh.2.1 k) a b).trans (j (f a) (f b)).symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.extend_unique hm hf
  have eq : (algebraMap M L).comp g = algebraMap F L := by
    apply (hh.extend_unique hv (embedding_comp hh.2.1 k)).unique
    · exact ⟨embedding_comp hg j,by rw [RingHom.comp_assoc,eg]; rfl⟩
    · exact ⟨k,rfl⟩
  intro y
  rw [← eq]
  exact (g y).property

omit [CharP K p] in
include K in
theorem nontrivial_generator [FiniteDimensional F L] (hd : Module.finrank F L = p)
    {z : L} (hz : F⟮z⟯ = ⊤) : z^p-z ≠ 0 := by
  intro he
  have ha : IsAlgebraic K z := by
    refine ⟨X^p-X,?_,by simpa using he⟩
    have hdg : (X ^ p - X : K[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
      rw [degree_X,degree_X_pow]
      exact_mod_cast hp.out.one_lt
    intro e
    simp [e] at hdg
  have := isAlgebraic_adjoin_simple ha.isIntegral
  have hm := mem_adjoin_simple_self K z
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic K⟮z⟯] at hm
  obtain ⟨a,ea⟩ := mem_bot.mp hm
  have hbot : (⊤ : IntermediateField F L) = ⊥ := by
    rw [← hz]
    apply bot_unique
    apply adjoin_simple_le_iff.mpr
    exact mem_bot.mpr ⟨algebraMap K F a,(IsScalarTower.algebraMap_apply K F L a).symm.trans ea⟩
  exact hp.out.ne_one (by rw [← hd,← IntermediateField.finrank_top',hbot,IntermediateField.finrank_bot])

omit [IsAlgClosed K] in
theorem residue_prime : CharP (Residue A) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  have h0 : (p : A) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue A),h0,map_zero]

omit [IsAlgClosed K] in
theorem normalize_value (hx : Transcendental K x) {a c : K}
    (ea : value B (algebraMap K F a) = value B (x - algebraMap K F c)) :
    value B ((x - algebraMap K F c) / algebraMap K F a) = 0 := by
  have hn := mt (value_eq_top_iff B _).mpr (ea ▸ finite_gamma hx c : value B (algebraMap K F a) ≠ ⊤)
  apply (WithTop.add_right_inj (show value B (algebraMap K F a) ≠ ⊤ by
    rw [ea]; exact finite_gamma hx c)).mp
  rw [← value_mul,div_mul_cancel₀ _ hn,zero_add,ea]

omit [IsAlgClosed K] in
theorem generate (hi : Immediate h) (hx : Transcendental K x)
    (hh : GeneratedHensel B K x) (k : IsValuedEmbedding B V (algebraMap F L))
    (hv : Henselian V) (a c : K)
    (ea : value B (algebraMap K F a) = value B (x - algebraMap K F c))
    (g : K[X]) (hg : g ≠ 0)
    (hs : ∀ i ∈ g.support, 0 < i ∧ ¬ p ∣ i)
    (hd : ∀ i ∈ g.support, ∀ j ∈ g.support, i < j →
        value A (g.coeff i) ≠ value A (g.coeff j))
    (z : L) (hz : F⟮z⟯ = ⊤)
    (he : z^p-z = algebraMap F L (aeval ((x - algebraMap K F c) / algebraMap K F a) g)) :
    GeneratedHensel V K z := by
  have := residue_prime (A := A) p
  obtain ⟨i,ii,least⟩ := Finset.exists_min_image g.support (fun i => value A (g.coeff i))
    (by simpa using hg)
  have hmin : ∀ j : ℕ, 0 < j → j ≠ i → value A (g.coeff i) < value A (g.coeff j) := by
    intro j _ ne
    by_cases jj : j ∈ g.support
    · apply lt_of_le_of_ne (least j jj)
      rcases lt_or_gt_of_ne ne with l|l
      · exact (hd j jj i ii l).symm
      · exact hd i ii j jj l
    rw [notMem_support_iff.mp jj,value_zero]
    exact lt_top_iff_ne_top.mpr (mt (value_eq_top_iff A _).mp (mem_support_iff.mp ii))
  let y := (x - algebraMap K F c) / algebraMap K F a
  have hy : value V (algebraMap F L y) = 0 := by
    rw [← value_one V,← map_one (algebraMap F L),transport_eq k,value_one]
    exact normalize_value hx ea
  apply minimal_hensel hv
  intro N hn
  let M := N.restrictScalars K
  have zm : z ∈ M := N.algebraMap_mem (⟨z,mem_adjoin_simple_self K z⟩ : K⟮z⟯)
  have gy : aeval (algebraMap F L y) g ∈ M := by
    rw [aeval_algebraMap_apply]
    change algebraMap F L (aeval ((x - algebraMap K F c) / algebraMap K F a) g) ∈ M
    rw [← he]
    exact M.sub_mem (pow_mem zm p) zm
  have ym := recover_root (mapped_immediate hi k y) hy g i (hs i ii).1
    (mt (CharP.cast_eq_zero_iff (Residue A) p i).mp (hs i ii).2)
    (mem_support_iff.mp ii) hmin M hn gy
  have xm : algebraMap F L x ∈ M := by
    have hnz : algebraMap K F a ≠ 0 := mt (value_eq_top_iff B _).mpr (ea ▸ finite_gamma hx c)
    have eq : x = y * algebraMap K F a + algebraMap K F c := by
      unfold y
      rw [div_mul_cancel₀ _ hnz,sub_add_cancel]
    rw [eq,map_add,map_mul,← IsScalarTower.algebraMap_apply K F L,
      ← IsScalarTower.algebraMap_apply K F L]
    exact M.add_mem (M.mul_mem ym (M.algebraMap_mem a)) (M.algebraMap_mem c)
  have allF := contain_hensel hh k hv M hn xm
  have sub : F⟮z⟯.toSubfield ≤ M.toSubfield := by
    apply adjoin_le_subfield
    · rintro _ ⟨b,rfl⟩
      exact allF b
    · exact Set.singleton_subset_iff.mpr zm
  rw [hz] at sub
  exact top_unique fun y _ => sub (show y ∈ (⊤ : IntermediateField F L) from mem_top)

end ASReduction
open ASReduction

-- Positive-value terms can stay in the reduced polynomial since recovery only uses the strict minimum.
theorem immediateAS : Laws.immediateAS.{u} := by
  intro K F L _ _ _ _ _ _ _ _ p hp _ A B V hr x hx hi hh k _ _ _ hd
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hv := henselian_algebraic hh.2.2.1 k
  obtain ⟨h,him⟩ := immediate_base hr hi hh
  obtain ⟨z,b,hz,ht⟩ := CyclicForms.artinSchreierGenerator F L p hd
  obtain ⟨c,a,g,d,ea,eb,hs,hdist⟩ := ASReduction.reduce p hr him hx hh b
  let w := z - algebraMap F L d
  have hw : F⟮w⟯ = ⊤ := by
    apply top_unique
    rw [← ht,adjoin_simple_le_iff]
    simpa [w] using F⟮w⟯.add_mem (mem_adjoin_simple_self F w) (F⟮w⟯.algebraMap_mem d)
  have ew : w^p-w = algebraMap F L (aeval ((x - algebraMap K F c) / algebraMap K F a) g) := by
    rw [eb,map_add,map_sub,map_pow] at hz
    unfold w
    rw [sub_pow_char]
    linear_combination hz
  have gn : g ≠ 0 := by
    intro e
    rw [e,map_zero,map_zero] at ew
    exact nontrivial_generator (K := K) p hd hw ew
  exact ⟨w,generate p him hx hh k hv a c ea g gn hs hdist w hw ew⟩

end JointFoundations.FND03.Valued
