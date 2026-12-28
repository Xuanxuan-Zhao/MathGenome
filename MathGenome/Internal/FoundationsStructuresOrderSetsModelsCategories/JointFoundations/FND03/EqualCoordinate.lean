import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EqualCoordinate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValueDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CyclicForms
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Mathlib.FieldTheory.PurelyInseparable.Exponent

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateDensity
noncomputable section
namespace JointFoundations.FND03.Valued
open Module IntermediateField Polynomial
universe u v w
set_option maxHeartbeats 250000
set_option linter.style.haveILetI false
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F}
  {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ} {t : F}

private lemma rational_not_pow (ht : Transcendental K t) (hp : p.Prime)
    {x : F} (hx : x ∈ K⟮t⟯) (he : x ^ p = t) : False := by
  obtain ⟨r,s,rfl⟩ := (mem_adjoin_simple_iff K x).mp hx
  have hn : aeval t s ≠ 0 := by
    intro h
    exact ht.ne_zero (by simpa [h, zero_pow hp.ne_zero] using he.symm)
  rw [div_pow, div_eq_iff (pow_ne_zero _ hn)] at he
  have h : r ^ p = X * s ^ p := (transcendental_iff_injective.mp ht) (by simpa using he)
  have hs : s ≠ 0 := fun h => hn (by rw [h,map_zero])
  have d := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero _ hs), natDegree_X,
    natDegree_pow] at d
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p s.natDegree)).mp
    (d ▸ dvd_mul_right p r.natDegree))

private lemma subAdj {D : Subfield F} {t : F} {k : Type*} [Field k] [Algebra k F] {s : Set F}
        (hs : s ⊆ (D⟮t⟯ : Set F)) (hk : ∀ a : k, algebraMap k F a ∈ D⟮t⟯)
        {y : F} (hy : y ∈ adjoin k s) : y ∈ D⟮t⟯ :=
      adjoin_induction k (motive := fun z _ => z ∈ D⟮t⟯) (fun _ h => hs h) hk
        (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hy

private lemma separating_parameter (E : Type w) [Field E] [Algebra E F]
    [Algebra.IsSeparable E F] [IsAlgClosed K] [hp : Fact p.Prime] [CharP F p]
    (ht : Transcendental K t) (he : Set.range (algebraMap E F) = (K⟮t⟯ : Set F)) :
    t ∉ (frobenius F p).fieldRange ∧
    (frobenius F p).fieldRange⟮t⟯ = ⊤ ∧ finrank (frobenius F p).fieldRange F = p := by
  let D := (frobenius F p).fieldRange
  have := (algebraMap E F).charP (algebraMap E F).injective p
  have nt : t ∉ D := by
    rintro ⟨x,hx⟩
    change x ^ p = t at hx
    have hm := mem_adjoin_simple_self E x
    rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable E F
      (Algebra.IsSeparable.isSeparable E x) p, hx] at hm
    have ht' : t ∈ (⊥ : IntermediateField E F) := by
      rw [mem_bot, he]
      exact mem_adjoin_simple_self K t
    exact rational_not_pow ht hp.out (x := x) (by
      change x ∈ (K⟮t⟯ : Set F)
      rw [← he, ← mem_bot]
      exact adjoin_simple_le_iff.mpr ht' hm) hx
  have powD (x : F) : x ^ p ∈ D := ⟨x,rfl⟩
  have gen : D⟮t⟯ = ⊤ := by
    apply top_unique
    intro x _
    have hx := subset_adjoin E Set.univ (Set.mem_univ x)
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' E F Set.univ p] at hx
    have inc {z : F} (hz : z ∈ D) : z ∈ D⟮t⟯ := IntermediateField.algebraMap_mem _ (⟨z,hz⟩ : D)
    refine subAdj (k := E) (D := D) (t := t) ?_ ?_ hx
    · rintro _ ⟨z,_,rfl⟩
      exact inc (powD z)
    · intro a
      have ha : algebraMap E F a ∈ (K⟮t⟯ : Set F) := he ▸ Set.mem_range_self a
      refine subAdj (k := K) (D := D) (t := t) (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self D t)) ?_ ha
      intro b
      obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b hp.out.pos
      rw [map_pow]
      exact inc (powD _)
  refine ⟨nt,gen,?_⟩
  let a : D := ⟨t^p,powD t⟩
  have irr := X_pow_sub_C_irreducible_of_prime hp.out (a := a) (by
    intro b hb
    have e : (b : F)^p = t^p := congrArg Subtype.val hb
    exact nt ((frobenius F p).injective e ▸ b.property))
  have heval : aeval t (X ^ p - C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hm := monic_X_pow_sub_C a hp.out.ne_zero
  have it : IsIntegral D t := ⟨_,hm,heval⟩
  change finrank D F = p
  rw [← finrank_top', ← gen, adjoin.finrank it,
    ← minpoly.eq_of_irreducible_of_monic irr heval hm, natDegree_sub_C, natDegree_X_pow]

theorem coordinatePResidue_conditional : Laws.coordinatePResidue.{u,v} := by
  intro K _ F _ _ A B i p _ _ t h _
  letI := (residueMap i).toAlgebra
  have := h.1.2.2.1
  have := residue_isAlgClosed A
  obtain ⟨H,_,_,_,j,_,_,sep,eq⟩ := h.2.2
  letI := (residueMap j).toAlgebra
  exact (separating_parameter _ h.2.1.2 eq (p := p)).2.2
private lemma hens_sep {E H : Type v} [Field E] [Field H] [Algebra E H]
    {V : ValuationSubring E} {W : ValuationSubring H}
    (h : IsHenselization.{v,v,v} V W) : Algebra.IsSeparable E H := by
  let L := AlgebraicClosure E
  obtain ⟨U,hu⟩ := exists_extension V (algebraMap E L)
  obtain ⟨S,hs,_,sep,_⟩ := henselization_exists.{v,v,v} hu
  obtain ⟨g,⟨_,eq⟩,_⟩ := h.2.2.2 S _ hs.2.2.2.1 _ hs.2.2.1
  let f : H →ₐ[E] S := { g with commutes' := fun x => DFunLike.congr_fun eq x }
  exact ⟨fun x => (isSeparable_map_iff f f.injective).mp
    (Algebra.IsSeparable.isSeparable E (f x))⟩

open private eval_field from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
open private reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue

private lemma unram_sep [FiniteDimensional K F] (h : Henselian B)
    (e : ramificationIndex i = 1) (d : DegreeEquality i)
    (s : letI := (residueMap i).toAlgebra
         Algebra.IsSeparable (Residue A) (Residue B)) : Algebra.IsSeparable K F := by
  letI := (residueMap i).toAlgebra
  have := (fundamental_inequality i inferInstance).2.1
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (Residue A) (Residue B)
  have sa := Algebra.IsSeparable.isSeparable (Residue A) a
  obtain ⟨q,m,r,x,hx,hq,_,deg,_⟩ := lift_minimal_residue i a h sa
  have gen : K⟮(x : F)⟯ = ⊤ := by
    apply eq_of_le_of_finrank_eq le_top
    unfold DegreeEquality residueDegree at d
    rw [e,one_mul] at d
    rw [deg,hx,← adjoin.finrank sa.isIntegral,ha,finrank_top',finrank_top']
    exact d.symm
  have ix : IsIntegral K (x : F) := Algebra.IsIntegral.isIntegral _
  have sx : IsSeparable K (x : F) := by
    have hd : (derivative ((q.map (integralMap i)).map (IsLocalRing.residue B))).eval a ≠ 0 := by
      rw [reduction,r,derivative_map,eval_map]
      exact Polynomial.Separable.aeval_derivative_ne_zero sa (minpoly.aeval _ _)
    have er : aeval (x : F) (q.map A.subtype) = 0 := by
      rw [← eval_field i q x,hq,map_zero]
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible ix)).mpr
    intro z
    apply hd
    rw [← hx, derivative_map,eval_map_apply]
    suffices hv : (derivative (q.map (integralMap i))).eval x = 0 by rw [hv,map_zero]
    apply Subtype.ext
    rw [derivative_map]
    change B.subtype _ = 0
    rw [eval_field, ← derivative_map]
    obtain ⟨b,hb⟩ := minpoly.dvd _ _ er
    rw [hb, derivative_mul,z,zero_mul,zero_add,map_mul,minpoly.aeval,zero_mul]
  have le := adjoin_simple_le_iff.mpr (show (x : F) ∈ separableClosure K F from sx)
  rw [gen] at le
  exact ⟨fun y => le (show y ∈ (⊤ : IntermediateField K F) from trivial)⟩

theorem coordinatePField_conditional : Laws.coordinatePField.{u,v} := by
  intro K _ F _ _ A B i p _ _ t h
  have base := h.elim And.left And.left
  have := base.2.2.1
  have sep : Algebra.IsSeparable K⟮t⟯ F := by
    rcases h with hv|hr
    · exact hens_sep hv.2.2
    obtain ⟨H,hh,_,fd,j,e,d,s,_⟩ := hr.2.2
    have := hens_sep hh
    have := unram_sep (i := j) base.2.2.2.1 e d s
    exact Algebra.IsSeparable.trans K⟮t⟯ H F
  have ht : Transcendental K t := by
    intro alg
    have := isAlgebraic_adjoin_simple alg.isIntegral
    have := Algebra.IsAlgebraic.trans K K⟮t⟯ F
    exact zero_ne_one ((trdeg_eq_zero (R := K) (A := F)).symm.trans base.2.2.2.2.2.1)
  exact separating_parameter K⟮t⟯ ht (by exact Subtype.range_coe) (p := p)

variable {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
  {W : ValuationSubring L} (j : IsValuedEmbedding B W (algebraMap F L))

private lemma pure_range [hp : Fact p.Prime] [CharP F p] [IsPurelyInseparable F L]
    (d : finrank F L = p) (r : finrank (frobenius F p).fieldRange F = p) :
    Set.range (fun x : L => x ^ p) = Set.range (algebraMap F L) := by
  have := charP_of_injective_ringHom (algebraMap F L).injective p
  have inc : Set.range (fun x : L => x ^ p) ⊆ Set.range (algebraMap F L) := by
    rintro _ ⟨x,rfl⟩
    have le := minpoly.natDegree_le (A := F) x
    rw [IsPurelyInseparable.minpoly_natDegree_eq' F p,d] at le
    have b : IsPurelyInseparable.elemExponent F x ≤ 1 :=
      (pow_right_strictMono₀ hp.out.one_lt).le_iff_le.mp (by simpa using le)
    have hx := IsPurelyInseparable.elemExponent_def' F p x
    rcases b.eq_or_lt with e|e
    · rwa [e,pow_one] at hx
    · rw [show IsPurelyInseparable.elemExponent F x = 0 by omega,pow_zero,pow_one] at hx
      exact pow_mem hx _
  let D := (frobenius F p).fieldRange
  let S : IntermediateField D F :=
    { (frobenius L p).fieldRange.comap (algebraMap F L) with
      algebraMap_mem' := by
        rintro ⟨_,y,rfl⟩
        exact ⟨algebraMap F L y,(map_pow _ _ _).symm⟩ }
  have := isSimpleOrder_of_finrank_prime D F (by rw [show finrank D F = p from r]; exact hp.out)
  have top : S = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left ?_
    intro bot
    apply hp.out.ne_one
    rw [← d, ← IntermediateField.bot_eq_top_iff_finrank_eq_one]
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := inc (Set.mem_range_self y)
    have hm : x ∈ S := ⟨y,hx.symm⟩
    rw [bot,mem_bot] at hm
    obtain ⟨⟨_,z,rfl⟩,rfl⟩ := hm
    apply mem_bot.mpr
    refine ⟨z,(frobenius L p).injective ?_⟩
    change (algebraMap F L z)^p = y^p
    rw [← map_pow]
    exact hx
  apply Set.Subset.antisymm inc
  rintro _ ⟨x,rfl⟩
  exact show x ∈ S from top.symm ▸ (show x ∈ (⊤ : IntermediateField D F) from trivial)

private lemma degree_bound (d : finrank F L = p) :
    0 < ramificationIndex j ∧ 0 < residueDegree j ∧ ramificationIndex j * residueDegree j ≤ p := by
  obtain ⟨he,hf,h⟩ := fundamental_inequality j inferInstance
  letI := (residueMap j).toAlgebra
  exact ⟨Nat.pos_of_ne_zero he.index_ne_zero, finrank_pos, d ▸ h⟩

private lemma degree_of_residue (d : finrank F L = p) {q : (Residue B)[X]}
    (irr : Irreducible q) (m : q.Monic) (deg : q.natDegree = p)
    (x : Residue W) (hx : (q.map (residueMap j)).eval x = 0) :
    DegreeEquality j ∧ residueDegree j = p := by
  letI := (residueMap j).toAlgebra
  have := (fundamental_inequality j inferInstance).2.1
  have hv : aeval x q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have le : p ≤ residueDegree j := by
    rw [← deg, minpoly.eq_of_irreducible_of_monic irr hv m]
    exact minpoly.natDegree_le x
  obtain ⟨he,_,hl⟩ := degree_bound j d
  have h := Nat.le_mul_of_pos_left (residueDegree j) he
  unfold DegreeEquality
  omega

private lemma val_near {x y : F} (h : B.valuation (x-y) < B.valuation x) :
    B.valuation y = B.valuation x := by
  rw [B.valuation.map_sub_swap] at h
  simpa [max_eq_right h.le] using B.valuation.map_add_of_distinct_val h.ne

open private distinct from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValueDensity

private lemma monomial_value (h : _root_.«JointFoundations».«FND03».«Valued».«ValueCoordinate» i p t) (x : F) (hx : x ≠ 0) :
    ∃ (a : K) (n : ℤ), a ≠ 0 ∧ B.valuation x = B.valuation (algebraMap K F a * t^n) := by
  obtain ⟨c,hc⟩ := ValueDensity.density i h x (finiteValue B (Units.mk0 x hx))
  rw [← value_unit, ← not_le, value_le_iff] at hc
  have hn : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨n,hn',eq,_⟩ := ValueDensity.minimum i h c hn
  rw [le_antisymm_iff,value_le_iff,value_le_iff] at eq
  exact ⟨_,n,Finsupp.mem_support_iff.mp hn', (val_near (lt_of_not_ge hc)).symm.trans
    (le_antisymm eq.2 eq.1)⟩

private lemma degree_of_value [hp : Fact p.Prime] (h : _root_.«JointFoundations».«FND03».«Valued».«ValueCoordinate» i p t)
    (d : finrank F L = p) {a : K} (ha : a ≠ 0) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n)
    (z : L) (hz : W.valuation (z^p) = W.valuation (algebraMap F L (algebraMap K F a * t^n))) :
    DegreeEquality j ∧ ramificationIndex j = p := by
  have tn := h.2.1.choose
  have nz : z ≠ 0 := by
    rintro rfl
    simp [zero_pow hp.out.ne_zero,ha,tn,zpow_ne_zero] at hz
  let e := ramificationIndex j
  obtain ⟨g,hg⟩ := (valueHom j).range.nsmul_index_mem (finiteValue W (Units.mk0 z nz))
  obtain ⟨x,rfl⟩ := finiteValue_surjective B g
  change valueMap j _ = e • _ at hg
  rw [valueMap_finiteValue,← finiteValue_pow] at hg
  have eq : W.valuation (algebraMap F L x) = W.valuation (z ^ e) := congrArg Units.val hg
  have ep : B.valuation ((x:F)^p) = B.valuation ((algebraMap K F a * t^n)^e) := by
    have hh : W.valuation (algebraMap F L ((x:F)^p)) =
        W.valuation (algebraMap F L ((algebraMap K F a * t^n)^e)) := by
      rw [map_pow,map_pow,map_pow,eq,← map_pow,← pow_mul,mul_comm e p,pow_mul,map_pow,hz,map_pow]
    exact le_antisymm ((j _ _).mpr hh.le) ((j _ _).mpr hh.ge)
  obtain ⟨b,m,hb,hx⟩ := monomial_value h x x.ne_zero
  rw [map_pow,hx,← map_pow,mul_pow,mul_pow,← map_pow,← map_pow,
      ← zpow_natCast (t^m),← zpow_natCast (t^n),← zpow_mul,← zpow_mul] at ep
  have em : m * (p : ℤ) = n * (e : ℤ) := by
    rcases lt_trichotomy (m * (p : ℤ)) (n * (e : ℤ)) with l|l|l
    · exact False.elim (distinct h (pow_ne_zero e ha) (pow_ne_zero p hb) l ep.symm)
    · exact l
    · exact False.elim (distinct h (pow_ne_zero p hb) (pow_ne_zero e ha) l ep)
  have pe : (p : ℤ) ∣ (e : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp ⟨m,em.symm.trans (mul_comm _ _)⟩).resolve_left hn
  have pd : p ∣ e := by exact_mod_cast pe
  obtain ⟨he,hf,hl⟩ := degree_bound j d
  have := Nat.le_of_dvd he pd
  have := Nat.le_mul_of_pos_right (ramificationIndex j) hf
  unfold DegreeEquality
  omega

open private mem_power_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

private lemma red_pow {z : L} (hz : z ∈ W) (p : ℕ) :
    residue W (z ^ p) = residue W z ^ p := by
  let y : W := ⟨z,hz⟩
  change residue W ↑(y^p) = residue W ↑y ^ p
  rw [residue_integral,residue_integral,map_pow]

private lemma root_degree [hp : Fact p.Prime] (d : finrank F L = p)
    {b : Residue B} (hb : ∀ a : Residue B, a^p ≠ b)
    (x : Residue W) (hx : x^p = residueMap j b) :
    DegreeEquality j ∧ residueDegree j = p := by
  refine degree_of_residue j d (X_pow_sub_C_irreducible_of_prime hp.out hb)
    (monic_X_pow_sub_C _ hp.out.ne_zero) (by simp) x ?_
  simp [hx]

theorem equalPure_conditional : Laws.equalPure.{u,v,w} := by
  intro K _ F _ _ A B i p hp _ t h L _ _ _ _ W j d
  have r := pure_range d (coordinatePField_conditional i p t h).2.2
  obtain ⟨z,hz⟩ := (show algebraMap F L t ∈ Set.range (fun x : L => x ^ p) by
    rw [r]; exact Set.mem_range_self _)
  change z^p = algebraMap F L t at hz
  have ev (hv : _root_.«JointFoundations».«FND03».«Valued».«ValueCoordinate» i p t) : DegreeEquality j ∧ ramificationIndex j = p := by
    refine degree_of_value j hv d (a := 1) one_ne_zero (n := 1)
      (fun he => hp.out.not_dvd_one (by exact_mod_cast he)) z ?_
    simp [hz]
  have er (hr : _root_.«JointFoundations».«FND03».«Valued».«ResidueCoordinate» i p t) : DegreeEquality j ∧ residueDegree j = p := by
    have := hr.1.2.1
    have := hr.1.2.2.1
    have := residue_isAlgClosed A
    letI := (residueMap i).toAlgebra
    have hm : z ∈ W := by
      rw [← mem_power_iff W _ hp.out.ne_zero,hz,← j.mem_iff,mem_iff_value_nonneg,hr.2.1.1]
    obtain ⟨H,_,_,_,k,_,_,sep,eq⟩ := hr.2.2
    letI := (residueMap k).toAlgebra
    have nt := (separating_parameter _ hr.2.1.2 eq (p := p)).1
    exact root_degree j d (b := residue B t) (fun a ha => nt ⟨a,ha⟩) (residue W z)
      (by rw [← red_pow hm,hz,residueMap_residue])
  exact ⟨r,h.elim (fun hv => (ev hv).1) (fun hr => (er hr).1),
    fun hv => (ev hv).2,fun hr => (er hr).2⟩

private lemma as_poly {E : Type*} [Field E] (hp : p.Prime) (b : E) :
    (X ^ p - X - C b).Monic ∧ (X ^ p - X - C b).degree = (p : WithBot ℕ) := by
  have lt : (X + C b).degree < (p : WithBot ℕ) := by
    rw [degree_X_add_C]
    exact_mod_cast hp.one_lt
  rw [sub_sub]
  exact ⟨monic_X_pow_sub lt, by rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact lt),
    degree_X_pow]⟩

private lemma no_as_root [hp : Fact p.Prime] (d : finrank F L = p) {z : L} {b : F}
    (hz : z^p-z = algebraMap F L b) (gen : F⟮z⟯ = ⊤) : ∀ a : F, a^p-a ≠ b := by
  have iz : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have deg := adjoin.finrank iz
  rw [gen,finrank_top',d] at deg
  obtain ⟨m,h⟩ := as_poly hp.out b
  have eq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic iz) m
    (minpoly.dvd F z (by simp [hz])) (by rw [natDegree_eq_of_degree_eq_some h,← deg])
  intro a ha
  apply (minpoly.irreducible iz).not_isRoot_of_natDegree_ne_one (deg ▸ hp.out.ne_one) (x := a)
  rw [← eq]
  simp [IsRoot,ha]

private lemma as_lift [Fact p.Prime] [CharP (Residue B) p] (hh : Henselian B)
    {b : F} (hb : b ∈ B) {a : Residue B} (ha : a^p-a = residue B b) :
    ∃ x : F, x^p-x = b := by
  let u : B := ⟨b,hb⟩
  have h : a^p-a = IsLocalRing.residue B u := ha.trans (residue_integral B u)
  obtain ⟨x,_,hx⟩ := hh (X^p-X-C u) a (by simp [h]) (by simp [derivative_X_pow])
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hx
  exact ⟨x,congrArg Subtype.val hx⟩

omit [FiniteDimensional F L] in
private lemma as_negative {b : F} {z : L} (hp : p.Prime) (hz : z^p-z = algebraMap F L b)
    (hn : z ∉ W) : W.valuation z < W.valuation (z^p) ∧
      W.valuation (z^p) = W.valuation (algebraMap F L b) := by
  have gt : 1 < W.valuation z := lt_of_not_ge (mt (W.valuation_le_one_iff z).mp hn)
  have le : W.valuation z < W.valuation (z^p) := by
    rw [map_pow]
    simpa using (pow_right_strictMono₀ gt hp.one_lt)
  refine ⟨le,?_⟩
  rw [← hz,sub_eq_add_neg,W.valuation.map_add_of_distinct_val (by rw [W.valuation.map_neg]; exact le.ne'),
    W.valuation.map_neg,max_eq_left le.le]

private lemma as_integral [hp : Fact p.Prime] [CharP (Residue B) p] (hh : Henselian B)
    (d : finrank F L = p) {z : L} {b : F} (hz : z^p-z = algebraMap F L b)
    (nr : ∀ a : F, a^p-a ≠ b) (hb : b ∈ B) : DegreeEquality j := by
  have hm : z ∈ W := by
    by_contra hn
    obtain ⟨le,eq⟩ := as_negative hp.out hz hn
    rw [eq] at le
    exact hn ((W.valuation_le_one_iff _).mp (le.le.trans
      ((W.valuation_le_one_iff _).mpr ((j.mem_iff _).mp hb))))
  rcases CyclicForms.artinSchreierDichotomy (Residue B) p (residue B b) with ⟨a,ha⟩|⟨irr,deg⟩
  · obtain ⟨x,hx⟩ := as_lift hh hb ha
    exact (nr x hx).elim
  refine (degree_of_residue j d irr (as_poly hp.out _).1 deg (residue W z) ?_).1
  let x : W := ⟨z,hm⟩
  have eq : residue W z ^ p - residue W z = residueMap j (residue B b) := by
    rw [residueMap_residue,← hz]
    change residue W ↑x ^ p - residue W ↑x = residue W ↑(x^p-x)
    rw [residue_integral,residue_integral,map_sub,map_pow]
  simp [eq]

section Reduction
variable [hp : Fact p.Prime] [CharP F p]
private def Reduced (p : ℕ) (V : Submodule K F) (b : F) : Prop :=
  ∃ x ∈ V, ∃ a : F, b = x + (a^p-a)

variable {V : Submodule K F}

private lemma reduced_add {x y : F} (hx : Reduced p V x) (hy : Reduced p V y) :
    Reduced p V (x+y) := by
  obtain ⟨u,hu,a,rfl⟩ := hx
  obtain ⟨v,hv,b,rfl⟩ := hy
  exact ⟨_, V.add_mem hu hv,a+b,by rw [add_pow_char]; abel⟩

omit [CharP F p] in
private lemma reduced_constant [IsAlgClosed K] (a : K) : Reduced p V (algebraMap K F a) := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root (X^p-X-C a)
    (by rw [(as_poly hp.out a).2]; exact_mod_cast hp.out.ne_zero)
  have eq : b^p-b = a := by simpa [IsRoot,sub_eq_zero] using hb
  exact ⟨0,V.zero_mem,algebraMap K F b,by rw [zero_add,← map_pow,← map_sub,eq]⟩

private lemma reduced_power [IsAlgClosed K] {x : F}
    (h : ∀ a : K, Reduced p V (a • x)) (a : K) : Reduced p V (a • (x^p)) := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  have e : b^p • (x^p) = (b • x)^p := by simp [Algebra.smul_def,mul_pow]
  rw [e, ← add_sub_cancel (b • x) ((b • x)^p)]
  exact reduced_add (h b) ⟨0,V.zero_mem,_,(zero_add _).symm⟩

private lemma reduced_span {S : Set F} {x : F} (hx : x ∈ Submodule.span K S)
    (h : ∀ y ∈ S, ∀ a : K, Reduced p V (a • y)) : Reduced p V x := by
  suffices ∀ a : K, Reduced p V (a • x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact fun a => ⟨0,V.zero_mem,0,by simp [zero_pow hp.out.ne_zero]⟩
  | add y z _ _ hy hz => exact fun a => by rw [smul_add]; exact reduced_add (hy a) (hz a)
  | smul a y _ hy => exact fun b => by rw [smul_smul]; exact hy _

private lemma reduced_near [CharP (Residue B) p] (hh : Henselian B) {x y : F}
    (h : 0 < value B (x-y)) (hy : Reduced p V y) : Reduced p V x := by
  let u : B := ⟨x-y,(mem_iff_value_nonneg B _).mpr h.le⟩
  have hu : residue B u = 0 := (residue_integral B u).trans
    (by rw [IsLocalRing.residue_eq_zero_iff,mem_maximalIdeal_iff_value_pos]; exact h)
  obtain ⟨a,ha⟩ := as_lift hh u.property (a := 0) (by rw [hu,zero_pow hp.out.ne_zero,sub_zero])
  have hs : Reduced p V (x-y) := ⟨0,V.zero_mem,a, (zero_add _).trans ha |>.symm⟩
  simpa using reduced_add hs hy

private lemma reduced_laurent (h : _root_.«JointFoundations».«FND03».«Valued».«ValueCoordinate» i p t) (x : F) :
    Reduced p (Submodule.span K ((fun n : ℤ => t^n) '' {n | ¬ (p : ℤ) ∣ n})) x := by
  have := h.1.2.1
  have := h.1.2.2.1
  obtain ⟨c,hc⟩ := ValueDensity.density i h x 0
  rw [WithTop.coe_zero] at hc
  apply reduced_near h.1.2.2.2.1 hc
  have hm : (c.sum fun j a => algebraMap K F a * t ^ j) ∈
      Submodule.span K (Set.range (fun n : ℤ => t^n)) := by
    apply Submodule.sum_mem
    intro n _
    dsimp only
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  apply reduced_span hm
  rintro _ ⟨n,rfl⟩
  dsimp only
  induction n using (measure Int.natAbs).wf.induction with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      intro a
      rw [zpow_zero,Algebra.smul_def,mul_one]
      exact reduced_constant a
    by_cases hd : (p : ℤ) ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have l : m.natAbs < ((p : ℤ)*m).natAbs := by
        rw [Int.natAbs_mul,Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (right_ne_zero_of_mul hn)) hp.out.one_lt
      have H := ih m l
      rw [mul_comm,zpow_mul,zpow_natCast]
      exact reduced_power H
    · exact fun a => ⟨_,Submodule.smul_mem _ a (Submodule.subset_span ⟨n,hd,rfl⟩),0,
        by simp [zero_pow hp.out.ne_zero]⟩
end Reduction

private lemma reduced_chains [hp : Fact p.Prime] [CharP F p] (h : _root_.«JointFoundations».«FND03».«Valued».«ResidueCoordinate» i p t)
    {S : Set (Residue B)} (hs : ChainBasis i p S) {b : Residue B → F}
    (one : b 1 = 1) (pow : ∀ x ∈ S, b (x^p) = b x ^ p)
    (dense : ∀ (x : F) (γ : Gamma B), ∃ y ∈ Submodule.span K (b '' S), ↑γ < value B (x-y))
    (x : F) : Reduced p (Submodule.span K (b '' (S \ ((fun z => z^p) '' S)))) x := by
  have := h.1.2.1
  have := h.1.2.2.1
  obtain ⟨y,hy,hc⟩ := dense x 0
  rw [WithTop.coe_zero] at hc
  apply reduced_near h.1.2.2.2.1 hc
  apply reduced_span hy
  rintro _ ⟨z,hz,rfl⟩
  by_cases he : z = 1
  · intro a
    rw [he,one,Algebra.smul_def,mul_one]
    exact reduced_constant a
  obtain ⟨⟨r,n⟩,⟨hr,hun⟩,e⟩ := hs.2.2.2.2.2.1.surjOn (show z ∈ S \ {1} from ⟨hz,he⟩)
  change r ^ (p ^ n) = z at e
  subst z
  clear he hz hun
  change r ∈ S \ ((fun x => x^p) '' S) at hr
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact fun a => ⟨_,Submodule.smul_mem _ a (Submodule.subset_span ⟨r,hr,rfl⟩),0,
        by simp [zero_pow hp.out.ne_zero]⟩
  | succ n ih =>
    have hm : r ^ (p ^ n) ∈ S := by
      clear ih
      induction n with
      | zero => simpa using hr.1
      | succ n hn => rw [pow_succ,pow_mul]; exact hs.2.2.2.1 _ hn
    rw [pow_succ,pow_mul,pow _ hm]
    exact reduced_power ih

omit [FiniteDimensional F L] in
private lemma shift_as [Fact p.Prime] [CharP F p] {b y a : F} {z : L}
    (hz : z^p-z = algebraMap F L b) (nr : ∀ x : F, x^p-x ≠ b) (e : b = y + (a^p-a)) :
    ∃ w : L, w^p-w = algebraMap F L y ∧ ∀ x : F, x^p-x ≠ y := by
  have := charP_of_injective_ringHom (algebraMap F L).injective p
  refine ⟨z-algebraMap F L a,?_,?_⟩
  · rw [sub_pow_char,show z^p-algebraMap F L a^p-(z-algebraMap F L a) =
        (z^p-z) - (algebraMap F L a^p-algebraMap F L a) by abel,
        hz,← map_pow,← map_sub,← map_sub,e,add_sub_cancel_right]
  · intro x hx
    apply nr (x+a)
    rw [e,← hx,add_pow_char]
    abel

private lemma cyclic_value [hp : Fact p.Prime] [CharP F p] (h : _root_.«JointFoundations».«FND03».«Valued».«ValueCoordinate» i p t)
    (d : finrank F L = p) {z : L} {b : F} (hz : z^p-z = algebraMap F L b)
    (nr : ∀ a : F, a^p-a ≠ b) : DegreeEquality j := by
  have := h.1.2.1
  obtain ⟨y,hy,a,eq⟩ := reduced_laurent h b
  obtain ⟨w,hw,nw⟩ := shift_as hz nr eq
  by_cases hm : y ∈ B
  · exact as_integral j h.1.2.2.2.1 d hw nw hm
  have hn : w ∉ W := fun e => hm ((j.mem_iff _).mpr (hw ▸ W.sub_mem (W.pow_mem e p) e))
  obtain ⟨c,hc,ec⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hy
  have ne : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at ec
    exact hm (ec ▸ B.zero_mem)
  obtain ⟨n,hn',hv,_⟩ := ValueDensity.minimum i h c ne
  rw [Finsupp.linearCombination_apply] at ec
  simp only [Algebra.smul_def] at ec
  rw [ec,le_antisymm_iff,value_le_iff,value_le_iff] at hv
  refine (degree_of_value j h d (Finsupp.mem_support_iff.mp hn')
    ((Finsupp.mem_supported K c).mp hc hn') w ?_).1
  rw [(as_negative hp.out hw hn).2]
  exact le_antisymm ((j _ _).mp hv.2) ((j _ _).mp hv.1)

private lemma head_nonpower {S : Set (Residue B)} (hs : ChainBasis i p S)
    (r : Residue B) (hr : r ≠ 0)
    (hm : letI := (residueMap i).toAlgebra
          r ∈ Submodule.span (Residue A) (S \ ((fun z => z^p) '' S))) :
    ∀ a : Residue B, a^p ≠ r := by
  letI := (residueMap i).toAlgebra
  let P := (fun z : Residue B => z^p) '' S
  have one : 1 ∈ P := ⟨1,hs.1,one_pow _⟩
  have sub : P ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs.2.2.2.1 x hx
  have li : LinearIndepOn (Residue A) id ((S \ P) ∪ P) :=
    hs.2.1.mono (Set.union_subset Set.sdiff_subset sub)
  have dis := ((linearIndepOn_id_union_iff Set.disjoint_sdiff_left).mp li).2.2
  intro a ha
  apply hr
  apply Submodule.disjoint_def.mp dis r hm
  have eq := hs.2.2.2.2.2.2
  change (Submodule.span (Residue A) (insert 1 P) : Set (Residue B)) = _ at eq
  rw [Set.insert_eq_of_mem one] at eq
  exact (show r ∈ (Submodule.span (Residue A) P : Set (Residue B)) by rw [eq]; exact ⟨a,ha⟩)

private lemma normalized_heads {S : Set (Residue B)} (hs : ChainBasis i p S)
    {b : Residue B → F} (hb : ∀ x ∈ S, b x ∈ B ∧ residue B (b x) = x)
    (least : ∀ (s : Finset S) (c : S → K) (m : S), m ∈ s →
        (∀ j ∈ s, Divides A (c m) (c j)) →
        value B (∑ j ∈ s, c j • b j) = value B (algebraMap K F (c m)))
    {y : F} (hy : y ∈ Submodule.span K (b '' (S \ ((fun z => z^p) '' S)))) (ny : y ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ value B (y / algebraMap K F a) = 0 ∧
      ∀ u : Residue B, u^p ≠ residue B (y / algebraMap K F a) := by
  let H := S \ ((fun z => z^p) '' S)
  let T := {x : S | x.val ∈ H}
  have e : b '' H = (fun x : S => b x) '' T := by
    ext z
    exact ⟨fun ⟨x,hx,hz⟩ => ⟨⟨x,hx.1⟩,hx,hz⟩,fun ⟨x,hx,hz⟩ => ⟨x,hx,hz⟩⟩
  change y ∈ Submodule.span K (b '' H) at hy
  rw [e] at hy
  obtain ⟨c,hc,eq⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hy
  have cn : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at eq
    exact ny eq.symm
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image c.support (fun j => A.valuation (c j))
    (Finsupp.support_nonempty_iff.mpr cn)
  have ne := Finsupp.mem_support_iff.mp hm
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at eq
  have v := least c.support c m hm hmax
  rw [eq] at v
  have unit : value B (y / algebraMap K F (c m)) = 0 := by
    rw [value_div,v]
    have nn : algebraMap K F (c m) ≠ 0 := by simp [ne]
    rw [value, dite_eq_right nn]
    simp
  refine ⟨_,ne,unit,head_nonpower hs _ ((residue_ne_zero_iff B _).mpr unit) ?_⟩
  letI := (residueMap i).toAlgebra
  let f (j : S) := algebraMap K F (c j / c m)
  have hf (j : S) (hj : j ∈ c.support) : f j ∈ B :=
    (i.mem_iff _).mp ((divides_iff_div_mem ne).mp (hmax j hj))
  have frac : y / algebraMap K F (c m) = ∑ j ∈ c.support, f j * b j := by
    rw [← eq,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,show f j = _ from map_div₀ (algebraMap K F) (c j) (c m),div_mul_eq_mul_div,div_eq_mul_inv]
  rw [frac]
  suffices ∀ s : Finset S, s ⊆ c.support →
      residue B (∑ j ∈ s, f j * b j) ∈ Submodule.span (Residue A) H from this _ (by exact le_rfl)
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [(residue_arithmetic B).1]
  | @insert j s hj ih =>
    intro hsub
    have sub : s ⊆ c.support := fun _ h => hsub (Finset.mem_insert_of_mem h)
    have jc := hsub (Finset.mem_insert_self j s)
    have mem (k : S) (hk : k ∈ c.support) := mul_mem (hf k hk) (hb k k.property).1
    rw [Finset.sum_insert hj]
    refine ((residue_arithmetic B).2.2 ⟨_,mem j jc⟩ ⟨_,B.sum_mem (fun k hk => mem k (sub hk))⟩).1.symm ▸ ?_
    apply Submodule.add_mem _ _ (ih sub)
    have red : residue B (f j * b j) = residue A (c j / c m) • j.val := by
      rw [Algebra.smul_def]
      change _ = residueMap i _ * _
      rw [residueMap_residue]
      refine Eq.trans ?_ (congrArg (residue B (f j) * ·) (hb j j.property).2)
      exact ((residue_arithmetic B).2.2 ⟨_,hf j jc⟩ ⟨_,(hb j j.property).1⟩).2.1
    rw [red]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ((Finsupp.mem_supported K c).mp hc jc))

private lemma scaled_as [hp : Fact p.Prime] (d : finrank F L = p) {z : L} {y c : F}
    (hz : z^p-z = algebraMap F L y) (hn : z ∉ W) (hc : c ≠ 0)
    (hu : value B (y / c^p) = 0) (hr : ∀ u : Residue B, u^p ≠ residue B (y / c^p)) :
    DegreeEquality j := by
  obtain ⟨lt,eq⟩ := as_negative hp.out hz hn
  let a := algebraMap F L c
  let b := algebraMap F L (y / c^p)
  have an : a ≠ 0 := by simp [a,hc]
  have bu : W.valuation b = 1 := by
    have ne := (residue_ne_zero_iff B _).mpr hu
    have e : residue W b ≠ 0 := by
      unfold b
      rw [← residueMap_residue]
      exact (map_ne_zero_iff _ (residueMap j).injective).mpr ne
    have u := (residue_ne_zero_iff W _).mp e
    let x : W := ⟨b,(mem_iff_value_nonneg W b).mpr u.ge⟩
    exact (W.valuation_eq_one_iff x).mp ((isUnit_iff_value_zero W x).mpr u)
  have eb : b = (z^p-z)/a^p := by rw [hz]; simp [b,a]
  have l : W.valuation ((z/a)^p - b) < 1 := by
    rw [← bu,eb,div_pow,← sub_div,sub_sub_cancel,map_div₀,map_div₀,hz,← eq]
    exact div_lt_div_of_pos_right lt (W.valuation.pos_iff.mpr (pow_ne_zero _ an))
  have ub : b ∈ W := (W.valuation_le_one_iff b).mp bu.le
  have un : (z/a)^p ∈ W := by
    apply (W.valuation_le_one_iff _).mp
    rw [W.valuation.map_sub_swap,← bu] at l
    exact (val_near l).le.trans bu.le
  have r := (residue_eq_iff W ⟨_,un⟩ ⟨_,ub⟩).mpr (by
    rw [← value_one W,← not_le,value_le_iff,map_one]
    exact l.not_ge)
  refine (root_degree j d hr (residue W (z/a)) ?_).1
  rw [← red_pow ((mem_power_iff W _ hp.out.ne_zero).mp un),residueMap_residue]
  exact r

theorem equalCyclic_conditional (chains : Laws.coordinateChains.{u,v})
    (density : Laws.coordinateDensity.{u,v}) : Laws.equalCyclic.{u,v,w} := by
  intro K _ F _ _ A B i p hp _ t h L _ _ _ _ _ W j d
  obtain ⟨z,x,hz,gen⟩ := CyclicForms.artinSchreierGenerator F L p d
  have nr := no_as_root d hz gen
  rcases h with hv|hr
  · exact cyclic_value j hv d hz nr
  have := hr.1.2.1
  have := hr.1.2.2.1
  obtain ⟨S,hs⟩ := chains i p t hr
  obtain ⟨_,_,b,_,_,_,_,_,_,_,one,lift,least,dense,_⟩ := density i p t hr S hs
  obtain ⟨y,hy,a,eq⟩ := reduced_chains hr hs one (fun r h => (lift r h).2.2.2) dense x
  obtain ⟨w,hw,nw⟩ := shift_as hz nr eq
  by_cases hm : y ∈ B
  · exact as_integral j hr.1.2.2.2.1 d hw nw hm
  have hn : w ∉ W := fun e => hm ((j.mem_iff _).mpr (hw ▸ W.sub_mem (W.pow_mem e p) e))
  obtain ⟨k,hk,hu,hnp⟩ := normalized_heads hs
    (fun r h => ⟨(lift r h).2.1,(lift r h).2.2.1⟩) least hy (fun e => hm (e ▸ B.zero_mem))
  obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq k hp.out.pos
  rw [map_pow] at hu hnp
  exact scaled_as j d hw hn (by simp [show c ≠ 0 from fun e =>
    hk (by rw [e,zero_pow hp.out.ne_zero])]) hu hnp

end JointFoundations.FND03.Valued

universe v8_closure_d766c964bf66a8d7_u0 v8_closure_d766c964bf66a8d7_u1 v8_closure_d766c964bf66a8d7_u2
theorem _root_.«JointFoundations».«FND03».«Valued».«coordinatePField» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«coordinatePField».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1} :=
  @_root_.«JointFoundations».«FND03».«Valued».«coordinatePField_conditional».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1}
theorem _root_.«JointFoundations».«FND03».«Valued».«coordinatePResidue» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«coordinatePResidue».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1} :=
  @_root_.«JointFoundations».«FND03».«Valued».«coordinatePResidue_conditional».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1}
theorem _root_.«JointFoundations».«FND03».«Valued».«equalCyclic» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«equalCyclic».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1, v8_closure_d766c964bf66a8d7_u2} :=
  @_root_.«JointFoundations».«FND03».«Valued».«equalCyclic_conditional».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1, v8_closure_d766c964bf66a8d7_u2} (@_root_.«JointFoundations».«FND03».«Valued».«coordinateChains».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1}) (@_root_.«JointFoundations».«FND03».«Valued».«coordinateDensity».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1})
theorem _root_.«JointFoundations».«FND03».«Valued».«equalPure» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«equalPure».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1, v8_closure_d766c964bf66a8d7_u2} :=
  @_root_.«JointFoundations».«FND03».«Valued».«equalPure_conditional».{v8_closure_d766c964bf66a8d7_u0, v8_closure_d766c964bf66a8d7_u1, v8_closure_d766c964bf66a8d7_u2}
