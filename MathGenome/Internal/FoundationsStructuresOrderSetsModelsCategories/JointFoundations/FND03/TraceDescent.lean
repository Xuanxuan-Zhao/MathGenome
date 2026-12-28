import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TraceDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TraceChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SlopeOne

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField RankOne Polynomial Module
namespace TraceDescent
universe u
set_option maxHeartbeats 1200000
open private outside_trans good_of_above good_eq immSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
open private transport_lt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private eq_of_better from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor

open Filter LinearOrderedAddCommGroupWithTop
open private near from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private strict_sum from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
open private Good above_exists change_d data_exists compare_data tail_witness tail_unique affine outside_ne
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope

variable {L N : Type u} [Field L] [Field N] [Algebra L N]
  {D : ValuationSubring L} {W : ValuationSubring N}
  {k : IsValuedEmbedding D W (algebraMap L N)} {x y : N}
  {r : Gamma W →+o ℝ}

/- An immediate algebraic extension absorbs every simple subextension.
The constant extension degree formula forces each such degree to be one. -/
lemma maximal (ht : Tame D) : AlgebraicallyMaximal D := by
  intro F _ _ V i alg hi b
  have := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := L) b)).finite
  have gen : IntermediateField.adjoin F (Set.range (algebraMap L⟮b⟯ F)) = ⊤ :=
    eq_top_iff.mpr (fun a _ => by
      simpa using (IntermediateField.adjoin F (Set.range (algebraMap L⟮b⟯ F))).algebraMap_mem a)
  have idv : IsValuedEmbedding V V (algebraMap F F) := fun _ _ => Iff.rfl
  have eq := (finiteConstants i idv (Descent.incl V L⟮b⟯) ht hi inferInstance gen).2.1
  have bot : L⟮b⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp
    (eq.symm.trans (finrank_self F))
  exact mem_bot.mp (bot ▸ mem_adjoin_simple_self L b : b ∈ (⊥ : IntermediateField L F))

/- Choose a polynomial past both the cut of the conjugate and the requested error bound.
Comparison with an approximation from the slope theorem keeps its leading coefficient. -/
lemma leading (hm : AlgebraicallyMaximal D) (hi : Immediate k)
    (ha : IsRankOne (Gamma D)) (hr : StrictMono r)
    (gx : GeneratedHensel W L x) (hx : OutsideCompletion W L x)
    (gy : GeneratedHensel W L y) (hy : OutsideCompletion W L y)
    (t : N) (ht : t ≠ 0) :
    ∃ d : L, d ≠ 0 ∧ ∃ f : L[X], SlopeData W x f 1 d ∧
      value W (algebraMap L N d * t) < value W (y - aeval x f) := by
  obtain ⟨_,_,i,d,_,dn,_,one,⟨p,hp⟩,all⟩ :=
    approximation_slope k hm hi ha r hr x gx hx y hy
  specialize one gy
  subst i
  obtain ⟨s,hs,hb⟩ := hy
  obtain ⟨z,hz,le₁,le₂⟩ : ∃ z : N, z ≠ 0 ∧ value W s ≤ value W z ∧
      value W (algebraMap L N d * t) ≤ value W z := by
    rcases le_total (value W s) (value W (algebraMap L N d * t)) with h|h
    · exact ⟨_,by simp [dn,ht],h,le_rfl⟩
    · exact ⟨_,hs,le_rfl,h⟩
  obtain ⟨f,hf⟩ := polynomial_density k hi ha x gx y z hz
  have good : Good L W y (aeval x f) := fun b => ((hb b).trans le₁).trans_lt hf
  obtain ⟨j,e,he⟩ := data_exists hm hi hx good
  obtain ⟨rfl,eq,l⟩ := compare_data hm hi hx hr (good_of_above hr ⟨s,hs,hb⟩ hp)
    good (all p hp).2.1 he
  exact ⟨d,dn,f,change_d he (outside_trans hm hi hx) eq l,le₂.trans_lt hf⟩

/- Taylor cofinality transfers the bound on the linear term to all constant approximations.
Uniqueness of the affine slope then gives slope one for a polynomial past the cut. -/
lemma recover (hm : AlgebraicallyMaximal D) (hi : Immediate k)
    (ha : IsRankOne (Gamma D)) (hr : StrictMono r)
    (gx : GeneratedHensel W L x) (hx : OutsideCompletion W L x)
    {z t : N} (hz : z ≠ 0) (ht : t ≠ 0)
    (hb : ∀ c : L, value W (x - algebraMap L N c) ≤ value W t)
    (g : L[X]) (err : value W (z*t) < value W (y - aeval x g))
    (lin : ∀ᶠ c in near L W x, value W (aeval x g - algebraMap L N (g.eval c)) =
      value W (z * (x - algebraMap L N c))) :
    OutsideCompletion W L y ∧ GeneratedHensel W L y := by
  have bound (c : L) : value W (z * (x - algebraMap L N c)) ≤ value W (z*t) := by
    rw [value_mul,value_mul]
    exact add_le_add le_rfl (hb c)
  have deg : 0 < g.natDegree := by
    by_contra! h
    obtain ⟨c,hc⟩ := tail_witness hi hx lin
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),aeval_C,eval_C,
      sub_self,value_zero] at hc
    exact (hc.trans_le (bound c)).not_gt (lt_top_iff_ne_top.mpr
      (mt (value_eq_top_iff W _).mp (mul_ne_zero hz ht)))
  obtain ⟨_,_,_,_,cof,_⟩ := taylor_slope k hm hi x (outside_trans hm hi hx) g deg
  have small (b : L) : value W (y - algebraMap L N b) ≤ value W (z*t) := by
    obtain ⟨c,hc,hg⟩ := tail_witness hi hx (lin.and (cof b))
    have lt := lt_of_lt_of_le hg (hc.trans_le (bound c))
    rw [eq_of_better (x := aeval x g - algebraMap L N b)
      (y := y - algebraMap L N b) (by
        rw [sub_sub_sub_cancel_right,← neg_sub y (aeval x g),value_neg]
        exact lt.trans err)]
    exact lt.le
  have hy : OutsideCompletion W L y := ⟨_,mul_ne_zero hz ht,small⟩
  have good : Good L W y (aeval x g) := fun b => (small b).trans_lt err
  obtain ⟨i,d,hd⟩ := data_exists hm hi hx good
  have one : (i : ℝ) = 1 := by
    apply tail_unique hi hx hr (a := coord W r (algebraMap L N d)) (b := coord W r z)
    filter_upwards [affine hx good hd r,lin] with c hc hl
    rw [← hc,one_mul]
    unfold coord
    rw [good_eq good,hl,value_mul]
    have hn := mt (value_eq_top_iff W z).mp hz
    have hn' := mt (value_eq_top_iff W _).mp (outside_ne hx c)
    generalize value W z = a at *
    generalize value W (x - algebraMap L N c) = b at *
    lift a to Gamma W using hn
    lift b to Gamma W using hn'
    rw [← WithTop.coe_add]
    exact map_add r a b
  have ei : i = 1 := by exact_mod_cast one
  subst i
  obtain ⟨p,hp⟩ := above_exists hi ha gx hy hr
  have gp := good_of_above hr hy hp
  obtain ⟨j,e,he⟩ := data_exists hm hi hx gp
  obtain ⟨rfl,_⟩ := compare_data hm hi hx hr good gp hd he
  exact ⟨hy,slope_one k hm hi ha r hr x gx hx y hy p e hp he⟩

/- When the coefficient sum has minimal value, both the approximation errors and the
Taylor remainders remain strictly smaller in magnitude than the respective bounds. -/
lemma combine {I : Type u} [Fintype I] (hm : AlgebraicallyMaximal D) (hi : Immediate k)
    (ha : IsRankOne (Gamma D)) (hr : StrictMono r)
    (gx : GeneratedHensel W L x) (hx : OutsideCompletion W L x)
    {t : N} (ht : t ≠ 0) (hb : ∀ c : L, value W (x - algebraMap L N c) ≤ value W t)
    (a d : I → L) (Y : I → N) (f : I → L[X])
    (an : ∀ i, a i ≠ 0) (sd : ∀ i, SlopeData W x (f i) 1 (d i))
    (fine : ∀ i, value W (algebraMap L N (d i) * t) < value W (Y i - aeval x (f i)))
    (zn : (∑ i, a i * d i) ≠ 0)
    (low : ∀ i, value D (∑ j, a j * d j) ≤ value D (a i * d i)) :
    let y := ∑ i, algebraMap L N (a i) * Y i
    OutsideCompletion W L y ∧ GeneratedHensel W L y := by
  let A := algebraMap L N
  let z := A (∑ i, a i * d i)
  let g := ∑ i, C (a i) * f i
  have nz : z ≠ 0 := ((_root_.map_ne_zero A).mpr zn)
  have est (i : I) (u w : N) (h : value W (A (d i) * u) < value W w) :
      value W (z * u) < value W (A (a i) * w) := by
    have le : value W z ≤ value W (A (a i * d i)) := by
      unfold z A
      rw [← not_lt,transport_lt k,not_lt]
      exact low i
    rw [map_mul,value_mul] at le
    rw [value_mul] at h
    rw [value_mul,value_mul]
    apply (add_le_add le le_rfl).trans_lt
    rw [add_assoc]
    exact (add_lt_add_iff_right_of_ne_top (mt (value_eq_top_iff W _).mp
      (by simp [A,an]))).mpr h
  apply recover hm hi ha hr gx hx nz ht hb g
  · simp only [g,map_sum,map_mul,aeval_C,← Finset.sum_sub_distrib,← mul_sub]
    apply strict_sum
    · rw [lt_top_iff_ne_top,Ne,value_eq_top_iff]
      exact mul_ne_zero nz ht
    exact fun i _ => est i _ _ (fine i)
  have ev : ∀ᶠ c in near L W x, ∀ i, taylorValue W x (f i) 1 c <
      value W (aeval x (f i) - A ((f i).eval c) - A (d i) * (x - A c)^1) := by
    rw [eventually_all]
    intro i
    have h : ∀ᶠ c in near L W x, _ := (sd i).2.2
    exact h.mono fun _ h => h.2
  filter_upwards [ev] with c hc
  apply eq_of_better
  rw [← neg_sub (aeval x g - _) (z * _),value_neg]
  conv_rhs => simp only [g,z,A,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,aeval_C,
    Finset.sum_mul,← Finset.sum_sub_distrib,mul_assoc,← mul_sub]
  apply strict_sum
  · rw [lt_top_iff_ne_top,Ne,value_eq_top_iff]
    exact mul_ne_zero nz (outside_ne hx c)
  intro i _
  apply est
  simpa only [taylorValue,← eq_of_better (sd i).2.1,one_nsmul,pow_one,value_mul,A] using hc i

variable {K M : Type u} [Field K] [Field M] [Algebra K L] [Algebra K M]
  [Algebra M N] [Algebra K N] [IsScalarTower K L N] [IsScalarTower K M N]
  {A : ValuationSubring K} {V : ValuationSubring M}
  [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional M N]

omit [FiniteDimensional M N] in
lemma galois (K : Type u) [Field K] [Algebra K L] [Algebra K M] [Algebra K N]
    [IsScalarTower K L N] [IsScalarTower K M N] [IsGalois K L]
    (gen : IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤) :
    IsGalois M N := by
  let f := IsScalarTower.toAlgHom K L N
  have sep : Algebra.IsSeparable M N := by
    constructor
    intro b
    apply mem_separableClosure_iff.mp
    apply Descent.full _ gen (P := (separableClosure M N).toSubfield)
      (fun a => (separableClosure M N).algebraMap_mem a)
    rintro _ ⟨a,rfl⟩
    exact mem_separableClosure_iff.mpr
      (((Algebra.IsSeparable.isSeparable K a).map f f.injective).tower_top M)
  have norm : Normal M N := by
    refine { toIsAlgebraic := inferInstance, splits' := fun b => ?_ }
    apply IntermediateField.splits_of_mem_adjoin (F := M) (L := N) (x := b) (S := Set.range (algebraMap L N))
    · rintro _ ⟨a,rfl⟩
      have h := (Algebra.IsIntegral.isIntegral (R := K) a).map f
      refine ⟨h.tower_top,h.minpoly_splits_tower_top ?_⟩
      have e := (Normal.splits (inferInstance : Normal K L) a).map (algebraMap L N)
      rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq] at e
      rw [minpoly.algHom_eq f f.injective]
      exact e
    · rw [gen]; trivial
  exact IsGalois.mk

lemma restrictions [IsGalois M N]
    (gen : IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤)
    (deg : finrank M N = finrank K L) :
    ∃ e : (L ≃ₐ[K] L) ≃ (N ≃ₐ[M] N), ∀ σ a,
      e σ (algebraMap L N a) = algebraMap L N (σ a) := by
  let R := fun ρ : N ≃ₐ[M] N => (ρ.restrictScalars K).restrictNormal L
  have comm (ρ : N ≃ₐ[M] N) (a : L) :
      algebraMap L N (R ρ a) = ρ (algebraMap L N a) :=
    (ρ.restrictScalars K).restrictNormal_commutes L a
  have bij : Function.Bijective R := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,deg]⟩
    intro ρ τ he
    let T := (⊤ : IntermediateField M N)
    have eq : ρ.toAlgHom.comp T.val = τ.toAlgHom.comp T.val := by
      apply IntermediateField.algHom_ext_of_eq_adjoin M gen.symm
      rintro _ ⟨a,rfl⟩
      exact (comm ρ a).symm.trans (by rw [he,comm]; rfl)
    ext b
    exact DFunLike.congr_fun eq (⟨b,mem_top⟩ : T)
  let e := Equiv.ofBijective R bij
  refine ⟨e.symm,fun σ a => ?_⟩
  rw [← comm]
  exact congrArg (fun τ : L ≃ₐ[K] L => algebraMap L N (τ a)) (e.apply_symm_apply σ)

omit [Algebra K M] [Algebra K N] [IsScalarTower K L N] [IsScalarTower K M N]
  [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional M N] in
lemma conjugate [IsGalois M N] (j : IsValuedEmbedding V W (algebraMap M N))
    (hv : Henselian V) (gx : GeneratedHensel W L x) (hx : OutsideCompletion W L x)
    (ρ : N ≃ₐ[M] N) (σ : L ≃ₐ[K] L)
    (comm : ∀ a, ρ (algebraMap L N a) = algebraMap L N (σ a)) :
    GeneratedHensel W L (ρ x) ∧ OutsideCompletion W L (ρ x) := by
  constructor
  · apply IK.generated_of_minimal gx.2.2.1
    intro P hp hxp b
    let e := ρ.toRingEquiv.toRingHom
    let Q := (P.toSubfield.comap e).toIntermediateField (K := L)
      (fun a => show ρ (algebraMap L N a) ∈ P by rw [comm]; exact P.algebraMap_mem _)
    have sub : L⟮x⟯ ≤ Q := adjoin_simple_le_iff.mpr hxp
    let f := (e.comp (algebraMap L⟮x⟯ N)).codRestrict P (fun a => sub a.property)
    have vf : IsValuedEmbedding (W.comap (algebraMap L⟮x⟯ N))
        (W.comap (algebraMap P N)) f := by
      intro a b
      rw [Descent.incl W P]
      exact embedding_comp gx.2.1 (Ramification.preserves j hv ρ) a b
    obtain ⟨g,⟨hg,eg⟩,_⟩ := IsHenselization.extend_unique gx hp vf
    have eq : (algebraMap P N).comp g = e := by
      apply (IsHenselization.extend_unique gx gx.2.2.1
        (embedding_comp gx.2.1 (Ramification.preserves j hv ρ))).unique
      · exact ⟨embedding_comp hg (Descent.incl W P),by rw [RingHom.comp_assoc,eg]; rfl⟩
      · exact ⟨Ramification.preserves j hv ρ,rfl⟩
    obtain ⟨c,rfl⟩ := ρ.surjective b
    change e c ∈ P
    rw [← eq]
    exact (g c).property
  · obtain ⟨t,ht,hb⟩ := hx
    refine ⟨t,ht,fun a => ?_⟩
    obtain ⟨c,rfl⟩ := σ.surjective a
    rw [← comm,← map_sub,Ramification.invariant j hv]
    exact hb c

/- For any henselian P containing K and b, adjoining L gives all of N.
The equal degrees over P and M force P = M. -/
lemma descend (i : IsValuedEmbedding A V (algebraMap K M)) (hi : Immediate i)
    (j : IsValuedEmbedding V W (algebraMap M N)) (k : IsValuedEmbedding D W (algebraMap L N))
    (ht : Tame A) (hv : Henselian V) (deg : finrank M N = finrank K L)
    (b : M) (gy : GeneratedHensel W L (algebraMap M N b)) :
    GeneratedHensel V K b := by
  apply IK.generated_of_minimal hv
  intro P hp bp
  let Q := IntermediateField.adjoin P (Set.range (algebraMap L N))
  have alg : Algebra.IsAlgebraic P Q := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨a,rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := K) a).map
      (IsScalarTower.toAlgHom K L N)).tower_top
  have jp := embedding_comp (Descent.incl V P) j
  have v : IsValuedEmbedding (V.comap (algebraMap P M)) (W.comap (algebraMap Q N))
      (algebraMap P Q) := by
    intro a c
    rw [Descent.incl W Q]
    exact jp a c
  have hq := henselian_algebraic hp v
  have sub : L⟮algebraMap M N b⟯.toSubfield ≤ Q.toSubfield := by
    apply adjoin_le_subfield
    · exact IntermediateField.subset_adjoin _ _
    · rintro _ rfl
      exact Q.algebraMap_mem (⟨b,bp⟩ : P)
  have gen : Q = ⊤ := top_unique fun a _ =>
    ClosedCase.minimal gy Q hq (fun c => sub c.property) a
  obtain ⟨ip,ih⟩ := immSub hi P
  obtain ⟨fd,eq,_⟩ := finiteConstants ip jp k ht ih inferInstance gen
  have one : finrank P M = 1 := by
    apply Nat.mul_right_cancel (show 0 < finrank M N from finrank_pos)
    rw [one_mul,finrank_mul_finrank,eq,deg]
  have top : P = ⊤ := finrank_eq_one_iff_eq_top.mp one
  rw [top]
  exact fun _ => mem_top

omit [Algebra K M] [Algebra K N] [IsScalarTower K L N] [IsScalarTower K M N] [IsGalois K L] in
lemma trace_mem [IsGalois M N] (e : (L ≃ₐ[K] L) ≃ (N ≃ₐ[M] N))
    (comm : ∀ σ a, e σ (algebraMap L N a) = algebraMap L N (σ a)) (a : L) (x : N) :
    ∃ b : M, algebraMap M N b =
      ∑ σ : L ≃ₐ[K] L, algebraMap L N (σ a) * e σ x := by
  let z := algebraMap L N a * x
  have eq : (∑ σ : L ≃ₐ[K] L, algebraMap L N (σ a) * e σ x) =
      ∑ ρ : N ≃ₐ[M] N, ρ z := by
    apply Fintype.sum_equiv e
    intro σ
    unfold z; rw [map_mul,comm]
  rw [eq]
  apply mem_bot.mp
  apply (IsGalois.mem_bot_iff_fixed _).mpr
  intro ρ
  rw [map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ : N ≃ₐ[M] N => τ z)

/- Choose a scalar by D06.5 and apply the slope estimate to the trace of ax. -/
lemma trace_generator (i : IsValuedEmbedding A V (algebraMap K M)) (hi : Immediate i)
    (j : IsValuedEmbedding V W (algebraMap M N)) (k : IsValuedEmbedding D W (algebraMap L N))
    (ht : Tame A) (hv : Henselian V) (hr : IsRankOne (Gamma A))
    (td : Tame D) (ik : Immediate k)
    (gen : IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤)
    (deg : finrank M N = finrank K L)
    (gx : GeneratedHensel W L x) (hx : OutsideCompletion W L x) :
    ∃ b : M, Transcendental K b ∧ GeneratedHensel V K b := by
  classical
  have : IsGalois M N := galois K gen
  obtain ⟨e,comm⟩ := restrictions gen deg
  have l : IsValuedEmbedding A D (algebraMap K L) := by
    intro a b
    rw [k,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K M N,IsScalarTower.algebraMap_apply K M N,← j,← i]
  have rank := Descent.rankAlg l hr
  have rankW := immediate_rank k ik rank
  have := rankW.1
  obtain ⟨s,hs⟩ := exists_gt (0 : Gamma W)
  obtain ⟨r,inj,ord,_⟩ := (RankOne.coordinates rankW s hs).2
  have mono : StrictMono r := fun a b h =>
    lt_of_le_of_ne ((ord a b).mpr h.le) (inj.ne h.ne)
  have hm := maximal td
  obtain ⟨t,ht',hb⟩ := hx
  have ox : OutsideCompletion W L x := ⟨t,ht',hb⟩
  have data (σ : L ≃ₐ[K] L) :=
    let h := conjugate j hv gx ox (e σ) σ (comm σ)
    leading hm ik rank mono gx ox h.1 h.2 t ht'
  choose d dn f sd fine using data
  obtain ⟨a,m,an,low,eq⟩ := trace_choice l ht.1
    ((ht.2 L D l inferInstance).2.2.1 inferInstance) d dn
  have nz : (∑ σ : L ≃ₐ[K] L, σ a * d σ) ≠ 0 := by
    rw [Ne,← value_eq_top_iff D,eq,← value_mul,value_eq_top_iff]
    exact mul_ne_zero an (dn m)
  have h := combine hm ik rank mono gx ox ht' hb (fun σ : L ≃ₐ[K] L => σ a) d
    (fun σ => e σ x) f (fun σ => by simp [an]) sd fine nz (by
      intro σ
      rw [eq,value_mul,Ramification.invariant l ht.1]
      exact add_le_add le_rfl (low σ))
  obtain ⟨b,eb⟩ := trace_mem e comm a x
  change OutsideCompletion W L _ ∧ GeneratedHensel W L _ at h
  rw [← eb] at h
  refine ⟨b,?_,descend i hi j k ht hv deg b h.2⟩
  intro alg
  exact outside_trans hm ik h.1 ((alg.algHom (IsScalarTower.toAlgHom K M N)).tower_top L)

end TraceDescent
universe u
theorem traceDescent : Laws.traceDescent.{u} := by
  intro K H M _ _ _ _ _ _ _ A B V h ht hr p hp hc hi fg tr hh
  by_cases hb : ∃ b : H, OutsideCompletion B K b
  · obtain ⟨i,ii⟩ := Descent.immH hi hr hh
    obtain ⟨L,N,_,_,_,_,_,_,_,_,D,W,j,k,fd,gal,td,gen,fn,deg,ik,x,_,ox,gx⟩ :=
      finiteDescent h ht hr p hp hc hi fg tr hh hb
    exact TraceDescent.trace_generator i ii j k ht hh.2.2.1 hr td ik gen deg gx ox
  · obtain ⟨t,trt,_,_,gt⟩ := completionGenerator h ht hr hi fg tr hh (not_exists.mp hb)
    refine ⟨_,?_,gt⟩
    let f := IsScalarTower.toAlgHom K H M
    exact fun alg => trt ((isAlgebraic_algHom_iff f f.injective).mp alg)

end JointFoundations.FND03.Valued
