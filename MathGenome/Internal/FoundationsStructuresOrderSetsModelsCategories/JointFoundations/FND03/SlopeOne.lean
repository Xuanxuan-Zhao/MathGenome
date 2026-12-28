import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SlopeOne
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne
open private stage stage_hens stage_range stage_agree stage_le closed_of_hens incl indV base_le from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private outside_trans compare_data good_degree good_of_above d_ne Good immSub rational_approx improve from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
open private transport_lt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private eq_of_better val_pow higher_sum from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private dense_near from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  {h : IsValuedEmbedding A B (algebraMap K L)} {x y : L}

/-- Embed the field built by iterated simple-root adjunction into any Henselian target.
The ambient algebraic extension need not be algebraically closed. -/
private theorem stage_map [Algebra.IsAlgebraic K L]
    {M : Type u} [Field M] {C : ValuationSubring M} (hc : Henselian C)
    {j : K →+* M} (hj : IsValuedEmbedding A C j)
    (hk : IsValuedEmbedding A B (algebraMap K L)) :
    let S := iSup (stage K B)
    ∃ g : S →+* M, IsValuedEmbedding (indV B S) C g ∧ g.comp (algebraMap K S) = j := by
  let S := iSup (stage K B)
  let P := AlgebraicClosure M
  let Q := AlgebraicClosure L
  let i := algebraMap M P
  let l := algebraMap L Q
  have : IsAlgClosure K Q := ⟨inferInstance,Algebra.IsAlgebraic.trans K L Q⟩
  obtain ⟨U,hu⟩ := exists_extension C i
  obtain ⟨V,hv⟩ := exists_extension B l
  obtain ⟨d,hd,ed⟩ := extend_valued_embedding (embedding_comp hk hv) (embedding_comp hj hu)
  have hr (x : S) : d (l x) ∈ i.fieldRange :=
    stage_range (embedding_comp hv hd) hu hc (K := K) (fun a => ⟨j a,(ed a).symm⟩) x
  let g := i.rangeRestrictFieldEquiv.symm.toRingHom.comp
    (((d.comp l).comp (algebraMap S L)).codRestrict i.fieldRange hr)
  have eg (x : S) : i (g x) = d (l x) :=
    i.rangeRestrictFieldEquiv_apply_symm_apply ⟨_,hr x⟩
  refine ⟨g,?_,?_⟩
  · intro x y
    rw [show Divides C (g x) (g y) ↔ _ from hu _ _,eg,eg]
    exact ((incl B S) x y).trans ((hv _ _).trans (hd _ _))
  · ext a
    apply i.injective
    rw [RingHom.comp_apply,eg]
    exact ed a

private theorem stage_full [Algebra.IsAlgebraic K L] (hb : Henselian B)
    (hs : ∀ a : L, a ∈ iSup (stage K B)) :
    IsHenselization.{u,u,u} (B.comap (algebraMap K L)) B := by
  have hk : IsValuedEmbedding (B.comap (algebraMap K L)) B (algebraMap K L) :=
    extends_iff_comap.mpr rfl
  refine ⟨inferInstance,hk,hb,?_⟩
  intro M _ C hc j hj
  obtain ⟨g,hg,eg⟩ := stage_map hc hj hk
  let S := iSup (stage K B)
  let i := (RingHom.id L).codRestrict S hs
  refine ⟨g.comp i,⟨fun a b => ((incl B S) (i a) (i b)).symm.trans (hg (i a) (i b)),eg⟩,?_⟩
  rintro k ⟨hk',ek⟩
  ext a
  have hi : IsValuedEmbedding B (indV B S) i := fun a b => ((incl B S) (i a) (i b)).symm
  exact stage_agree hk' (embedding_comp hi hg) (K := K)
    (fun b => (DFunLike.congr_fun ek b).trans (DFunLike.congr_fun eg b).symm) (i a)

private theorem over_mem (H : IntermediateField K L) (hx : x ∈ H)
    [Algebra.IsAlgebraic K⟮x⟯ L] : Algebra.IsAlgebraic H L :=
  by
    let N := IntermediateField.extendScalars (adjoin_simple_le_iff.mpr hx)
    have hn : Algebra.IsAlgebraic N L := Algebra.IsAlgebraic.tower_top (K := K⟮x⟯) N
    exact hn

private theorem exchange (gx : GeneratedHensel B K x)
    (tx : Transcendental K x) (ty : Transcendental K y) : Algebra.IsAlgebraic K⟮y⟯ L := by
  have := gx.1
  have hy : IsAlgebraic K⟮x⟯ y := Algebra.IsAlgebraic.isAlgebraic _
  have hx : IsAlgebraic K⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton tx ty (isAlgebraic_adjoin_iff.mp hy))
  let H := K⟮y⟯⟮x⟯
  have : Algebra.IsAlgebraic H L := over_mem (H.restrictScalars K) (mem_adjoin_simple_self _ x)
  have : Algebra.IsAlgebraic K⟮y⟯ H := isAlgebraic_adjoin_simple hx.isIntegral
  exact Algebra.IsAlgebraic.trans _ H _

private theorem full_of_mem (gx : GeneratedHensel B K x)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (hx : x ∈ H) :
    ∀ z : L, z ∈ H := by
  let N := IntermediateField.extendScalars (adjoin_simple_le_iff.mpr hx)
  have hn : Henselian (indV B N) := hh
  have hk := incl B K⟮x⟯
  obtain ⟨g,⟨hg,eg⟩,hu⟩ := gx.2.2.2 N _ hn _ (restrict_extension hk N)
  have e : (algebraMap N L).comp g = RingHom.id L := by
    apply (gx.2.2.2 L _ gx.2.2.1 _ hk).unique
    · refine ⟨embedding_comp hg (incl B N),?_⟩
      rw [RingHom.comp_assoc,eg]
      rfl
    · exact ⟨embedding_id B,rfl⟩
  intro z
  exact (show (g z : L) = z from DFunLike.congr_fun e z) ▸ (g z).property

private theorem simple_eq (gx : GeneratedHensel B K x)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (ha : IsAlgebraic H x) :
    H⟮x⟯ = ⊤ := by
  have := isAlgebraic_adjoin_simple ha.isIntegral
  have hn := henselian_algebraic hh (restrict_extension (incl B H) H⟮x⟯)
  exact top_unique fun z _ => full_of_mem gx (H⟮x⟯.restrictScalars K) hn
    (mem_adjoin_simple_self H x) z

private theorem degree_eq (gx : GeneratedHensel B K x)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (ha : IsAlgebraic H x) :
    Module.finrank H L = (minpoly H x).natDegree := by
  rw [← adjoin.finrank ha.isIntegral,simple_eq gx H hh ha,finrank_top']

/-- If the degree over H is m, adjoining x to a Henselian subfield containing
x^m already gives L in degree at most m. Hence the subfield equals H. -/
private theorem degree_compare (gx : GeneratedHensel B K x)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (ha : IsAlgebraic H x)
    {m : ℕ} (hm : 0 < m) {b : H} (he : minpoly H x = X ^ m - C b)
    (J : IntermediateField K L) (hj : J ≤ H) (hs : Henselian (indV B J))
    (hmj : x^m ∈ J) : H = J := by
  let c : J := ⟨x^m,hmj⟩
  have ec : aeval x (X^m - C c) = 0 := by rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]; rfl
  have mc : (X^m - C c).Monic := monic_X_pow_sub_C _ hm.ne'
  have aj : IsAlgebraic J x := ⟨_,mc.ne_zero,ec⟩
  have ft : FiniteDimensional J L := by
    apply FiniteDimensional.of_finrank_pos
    rw [degree_eq gx J hs aj]
    exact minpoly.natDegree_pos aj.isIntegral
  symm
  apply eq_of_le_of_finrank_eq' hj
  refine le_antisymm ?_ (finrank_le_of_le_left hj)
  rw [degree_eq gx J hs aj,degree_eq gx H hh ha,he,natDegree_X_pow_sub_C]
  simpa only [natDegree_X_pow_sub_C] using natDegree_le_natDegree (minpoly.min J x mc ec)

private theorem stage_bounds (hb : Henselian B) (F H : IntermediateField K L)
    (hh : Henselian (indV B H)) (hf : F ≤ H) :
    let J := (iSup (stage F B) : IntermediateField F L).restrictScalars K
    J ≤ H ∧ Henselian (indV B J) ∧ F ≤ J := by
  let N := IntermediateField.extendScalars hf
  have hn : Henselian (indV B N) := hh
  have le : iSup (stage F B) ≤ N := stage_le (closed_of_hens hn)
  exact ⟨fun _ hz => le hz,stage_hens F hb,base_le F _⟩

private theorem power_stage (gx : GeneratedHensel B K x)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (ha : IsAlgebraic H x)
    {m : ℕ} (hm : 0 < m) {b : H} (he : minpoly H x = X ^ m - C b) :
    H = (iSup (stage K⟮x^m⟯ B) : IntermediateField K⟮x^m⟯ L).restrictScalars K := by
  have hb := minpoly.aeval H x
  rw [he,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at hb
  have hmH : x^m ∈ H := by rw [hb]; exact b.property
  obtain ⟨hj,hs,le⟩ := stage_bounds gx.2.2.1 K⟮x^m⟯ H hh (adjoin_simple_le_iff.mpr hmH)
  exact degree_compare gx H hh ha hm he _ hj hs (le (mem_adjoin_simple_self K _))

open Filter Topology
private theorem stage_dense [Algebra.IsAlgebraic K L]
    (hr : IsRankOne (Gamma A)) (hk : IsValuedEmbedding A B (algebraMap K L))
    (hy : y ∈ iSup (stage K B)) (t : K) (ht : t ≠ 0) :
    ∃ a : K, value B (algebraMap K L t) < value B (y - algebraMap K L a) := by
  let S := iSup (stage K B)
  let z : S := ⟨y,hy⟩
  obtain ⟨M,_,V,f,_,hd,_,hm,k,_⟩ := RankOne.completion A hr
  obtain ⟨g,hg,eg⟩ := stage_map hm k hk
  have hn : V.v.restrict (f t) ≠ 0 := by simp [ht]
  obtain ⟨a,ha⟩ := dense_near hd (b := g z)
    (P := fun b => V.v.restrict (b - g z) < V.v.restrict (f t))
    (Valued.mem_nhds.mpr ⟨Units.mk0 _ hn,Set.Subset.rfl⟩)
  refine ⟨a,?_⟩
  have e : value (indV B S) (algebraMap K S t) <
      value (indV B S) (z - algebraMap K S a) := by
    rw [← transport_lt hg,map_sub,← RingHom.comp_apply,eg,← RingHom.comp_apply g,eg,
      ← neg_sub,value_neg,← not_le,← divides_iff_value_le]
    exact fun he => (V.v.restrict_lt_iff.mp ha).not_ge
      ((V.v.isEquiv_valuation_valuationSubring _ _).mpr he)
  rw [← transport_lt (incl B S),map_sub] at e
  exact e

private theorem stage_poly (hi : Immediate h) (ha : IsRankOne (Gamma A))
    {z : L} [Algebra.IsAlgebraic K⟮z⟯ L]
    (hy : y ∈ iSup (stage K⟮z⟯ B)) (oy : OutsideCompletion B K y) :
    ∃ g : K[X], Good K B y (aeval z g) := by
  obtain ⟨k,hk⟩ := immSub hi K⟮z⟯
  obtain ⟨t,ht,hb⟩ := oy
  obtain ⟨a,ea⟩ := immediate_improve h hi t ht
  let b := algebraMap K K⟮z⟯ a
  have en : b ≠ 0 := by
    intro e
    have ez : algebraMap K L a = 0 := (congrArg K⟮z⟯.val e).trans (map_zero _)
    rw [ez,sub_zero] at ea
    exact ea.false
  obtain ⟨w,hw⟩ := stage_dense (immediate_rank k hk ha) (incl B K⟮z⟯) hy b en
  obtain ⟨g,hg⟩ := rational_approx hi (immediate_rank h hi ha) z w w.property t ht
  refine ⟨g,fun c => (hb c).trans_lt ?_⟩
  rw [← sub_add_sub_cancel y (w : L) (aeval z g)]
  exact (lt_min ((eq_of_better ea).symm.trans_lt hw) hg).trans_le (value_add_ge B _ _)

variable {r : Gamma B →+o ℝ} {f : K[X]} {d : K}

private theorem linear_min (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ox : OutsideCompletion B K x) (hr : StrictMono r)
    (hf : Good K B y (aeval x f)) (hd : SlopeData B x f 1 d)
    {g : K[X]} (hg : Good K B y (aeval x g)) :
    value B (aeval x (hasseDeriv 1 g)) = value B (algebraMap K L d) ∧
    ∃ c : K, ∀ j : ℕ, 0 < j → j ≠ 1 → taylorValue B x g 1 c < taylorValue B x g j c := by
  obtain ⟨i,ip,_,⟨a,ha⟩,_,⟨e,he⟩,hu⟩ :=
    taylor_slope h hm hi x (outside_trans hm hi ox) g (good_degree hg)
  obtain ⟨b,hb⟩ := hu e he
  have se : SlopeData B x g i e := by
    refine ⟨ip,he,?_⟩
    rcases le_total (value B (x-algebraMap K L a)) (value B (x-algebraMap K L b)) with l|l
    · exact ⟨b,fun c t => ⟨(ha c (l.trans_lt t)).1,(hb c t).2⟩⟩
    · exact ⟨a,fun c t => ⟨(ha c t).1,(hb c (l.trans_lt t)).2⟩⟩
  obtain ⟨rfl',eq,_⟩ := compare_data hm hi ox hr hf hg hd se
  subst i
  obtain ⟨c,hc⟩ := improve hi ox a
  exact ⟨(eq_of_better he).symm.trans eq,c,(ha c hc).2⟩

/-- Every approximant in the power coordinate has zero derivative when the
characteristic divides m, contradicting the common linear minimum. -/
private theorem no_power (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ha : IsRankOne (Gamma A)) (ox : OutsideCompletion B K x) (hr : StrictMono r)
    (gx : GeneratedHensel B K x) (oy : OutsideCompletion B K y)
    (hf : Good K B y (aeval x f)) (hd : SlopeData B x f 1 d)
    {m : ℕ} (mp : 0 < m) (mz : (m : K) = 0)
    (hy : y ∈ iSup (stage K⟮x^m⟯ B)) : False := by
  have := gx.1
  have ax : IsAlgebraic K⟮x^m⟯ x := IsAlgebraic.of_pow mp
    (isAlgebraic_algebraMap (⟨x^m,mem_adjoin_simple_self K _⟩ : K⟮x^m⟯))
  let T := K⟮x^m⟯⟮x⟯
  have : Algebra.IsAlgebraic T L := over_mem (T.restrictScalars K) (mem_adjoin_simple_self _ x)
  have : Algebra.IsAlgebraic K⟮x^m⟯ T := isAlgebraic_adjoin_simple ax.isIntegral
  have : Algebra.IsAlgebraic K⟮x^m⟯ L := Algebra.IsAlgebraic.trans _ T _
  obtain ⟨g,hg⟩ := stage_poly hi ha hy oy
  have hg' : Good K B y (aeval x (g.comp (X^m))) := by simpa [aeval_comp] using hg
  have e := (linear_min hm hi ox hr hf hd hg').1
  rw [hasseDeriv_one,derivative_comp,derivative_X_pow,mz,map_zero,
    zero_mul,zero_mul,map_zero,value_zero,eq_comm,value_eq_top_iff] at e
  exact d_ne hd ((algebraMap K L).injective (e.trans (map_zero _).symm))

private theorem cofinal_value [Algebra.IsAlgebraic K L]
    (hk : IsValuedEmbedding A B (algebraMap K L)) (z : L) (hz : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ value B z ≤ value B (algebraMap K L a) := by
  let u := Units.mk0 z hz
  obtain ⟨n,hn,b,hb⟩ := value_torsion hk (finiteValue B u)
  obtain ⟨a,rfl⟩ := finiteValue_surjective A b
  by_cases hp : 0 ≤ finiteValue B u
  · refine ⟨a,a.ne_zero,?_⟩
    change value B (u : L) ≤ value B ((Units.map (algebraMap K L).toMonoidHom a : Lˣ) : L)
    rw [value_unit,value_unit,WithTop.coe_le_coe,← valueMap_finiteValue hk,← hb]
    simpa using nsmul_le_nsmul_left hp (show 1 ≤ n from hn)
  · refine ⟨1,one_ne_zero,?_⟩
    change value B (u : L) ≤ _
    rw [value_unit,map_one,value_one,← WithTop.coe_zero,WithTop.coe_le_coe]
    exact le_of_not_ge hp

private theorem taylor_diff (B : ValuationSubring L) (x z : L) (g : K[X])
    (hd : aeval x (hasseDeriv 1 g) ≠ 0) (hz : z - x ≠ 0)
    (hl : ∀ i : ℕ, value B (aeval x (hasseDeriv 1 g)) <
      value B (aeval x (hasseDeriv (i+2) g)) + (i+1) • value B (z-x)) :
    value B (aeval z g - aeval x g) =
      value B (aeval x (hasseDeriv 1 g)) + value B (z-x) := by
  let a (i : ℕ) := aeval x (hasseDeriv i g)
  have ex : aeval z g = (∑ i ∈ Finset.range g.natDegree, a (i+2) * (z-x)^(i+2)) +
      a 1 * (z-x) + aeval x g := by
    rw [← eval_map_algebraMap,← taylor_eval_sub x,
      eval_eq_sum_range' (n := g.natDegree+2) (by rw [natDegree_taylor,natDegree_map]; omega),
      Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [taylor_coeff,hasseDeriv_map,eval_map_algebraMap,zero_add,pow_one,pow_zero,mul_one,
      hasseDeriv_zero,LinearMap.id_apply,a]
  have e : value B (a 1 * (z-x)) = _ := value_mul B _ _
  have fin : value B (a 1 * (z-x)) ≠ ⊤ := mt (value_eq_top_iff B _).mp (mul_ne_zero hd hz)
  have lt := higher_sum fin (Finset.range g.natDegree)
    (fun i => a (i+2) * (z-x)^(i+2)) (by
      intro i _
      rw [e,value_mul,val_pow,succ_nsmul,← add_assoc]
      exact WithTop.add_lt_add_right (mt (value_eq_top_iff B _).mp hz) (hl i))
  rw [ex,add_sub_cancel_right,value_add_eq_min B _ _ lt.ne',min_eq_right lt.le,e]

open private finite_gamma from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private transport_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate

private theorem diff_under_embedding {M : Type u} [Field M] [Algebra K M]
    {V : ValuationSubring M} (j k : L →ₐ[K] M) (hj : IsValuedEmbedding B V j.toRingHom)
    (hv : ∀ a, value V (k a) = value V (j a))
    (hne : k x - j x ≠ 0) (tx : Transcendental K x)
    (g : K[X]) (hd : d ≠ 0)
    (he : value B (aeval x (hasseDeriv 1 g)) = value B (algebraMap K L d))
    (c : K) (hc : ∀ i : ℕ, 0 < i → i ≠ 1 → taylorValue B x g 1 c < taylorValue B x g i c) :
    value V (aeval (k x) g - aeval (j x) g) =
      value V (j (algebraMap K L d)) + value V (k x - j x) := by
  have eq : value V (aeval (j x) (hasseDeriv 1 g)) = value V (j (algebraMap K L d)) := by
    rw [aeval_algHom_apply]
    exact (transport_eq hj _ _).mpr he
  rw [← eq]
  apply taylor_diff V _ _ g _ hne
  · intro i
    have e := hc (i+2) (by omega) (by omega)
    unfold taylorValue at e
    rw [one_smul,succ_nsmul,← add_assoc,WithTop.add_lt_add_iff_right (finite_gamma tx c)] at e
    rw [← val_pow,← value_mul] at e
    have l := (transport_lt hj _ _).mpr e
    change value V (j _) < value V (j (_ * _)) at l
    rw [map_mul,map_pow,value_mul,val_pow] at l
    rw [aeval_algHom_apply,aeval_algHom_apply]
    apply l.trans_le
    apply add_le_add le_rfl
    apply nsmul_le_nsmul_right
    have ec : k x - j x = k (x - algebraMap K L c) + -(j (x - algebraMap K L c)) := by
      rw [map_sub,map_sub,k.commutes,j.commutes]; ring
    rw [ec]
    apply le_trans _ (value_add_ge V _ _)
    rw [hv,value_neg,min_self]
  · intro e
    rw [e,value_zero,eq_comm,value_eq_top_iff] at eq
    exact hd ((algebraMap K L).injective (j.injective (eq.trans (map_zero j).symm) |>.trans
      (map_zero _).symm))

/-- Compare the Taylor expansion directly at two conjugates. Their distance in
value is at least every base approximation value. The linear term therefore
determines the value of the difference, even for arbitrarily precise approximants. -/
private theorem fixed_x (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ha : IsRankOne (Gamma A)) (ox : OutsideCompletion B K x) (hr : StrictMono r)
    (gx : GeneratedHensel B K x) (oy : OutsideCompletion B K y)
    (hf : Good K B y (aeval x f)) (hd : SlopeData B x f 1 d)
    {M : Type u} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [Algebra.IsAlgebraic L M] {V : ValuationSubring M}
    (hj : IsValuedEmbedding B V (algebraMap L M)) (k : L →ₐ[K] M)
    (hv : ∀ a, value V (k a) = value V (algebraMap L M a))
    (hy : k y = algebraMap L M y) : k x = algebraMap L M x := by
  let j := IsScalarTower.toAlgHom K L M
  by_contra hn
  have nz : k x - j x ≠ 0 := sub_ne_zero.mpr hn
  have nd : j (algebraMap K L d) ≠ 0 := by simp [d_ne hd]
  obtain ⟨t,ht,lt⟩ := cofinal_value hj _ (mul_ne_zero nd nz)
  rw [value_mul] at lt
  obtain ⟨s,hs,hb⟩ := oy
  obtain ⟨w,hw,sw,tw⟩ : ∃ w : L, w ≠ 0 ∧ value B s ≤ value B w ∧ value B t ≤ value B w := by
    rcases le_total (value B s) (value B t) with e|e
    · exact ⟨t,ht,e,le_rfl⟩
    · exact ⟨s,hs,le_rfl,e⟩
  obtain ⟨g,hg⟩ := polynomial_density h hi ha x gx y w hw
  have good : Good K B y (aeval x g) := fun b => ((hb b).trans sw).trans_lt hg
  obtain ⟨he,c,hc⟩ := linear_min hm hi ox hr hf hd good
  have e := diff_under_embedding j k hj hv nz (outside_trans hm hi ox) g (d_ne hd) he c hc
  have l : value V (j t) < value V (j (y - aeval x g)) :=
    (transport_lt hj _ _).mpr (tw.trans_lt hg)
  apply (e.trans_le lt).not_gt
  rw [aeval_algHom_apply,aeval_algHom_apply]
  have ee : k (aeval x g) - j (aeval x g) = j (y - aeval x g) + -k (y - aeval x g) := by
    change k y = j y at hy
    rw [map_sub,map_sub,hy]; ring
  rw [ee]
  apply lt_of_lt_of_le _ (value_add_ge V _ _)
  rw [value_neg,hv]
  exact lt_min l l

private theorem purely (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ha : IsRankOne (Gamma A)) (ox : OutsideCompletion B K x) (hr : StrictMono r)
    (gx : GeneratedHensel B K x) (oy : OutsideCompletion B K y)
    (hf : Good K B y (aeval x f)) (hd : SlopeData B x f 1 d)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (hy : y ∈ H)
    [Algebra.IsAlgebraic H L] : IsPurelyInseparable H L := by
  let M := AlgebraicClosure L
  have : IsAlgClosure H M := ⟨inferInstance,Algebra.IsAlgebraic.trans H L M⟩
  obtain ⟨V,hv⟩ := exists_extension B (algebraMap L M)
  let j := IsScalarTower.toAlgHom H L M
  have hj : IsValuedEmbedding (indV B H) V (algebraMap H M) :=
    embedding_comp (incl B H) hv
  have eq (k : L →ₐ[H] M) : k = j := by
    have e (a : H) : k a = j a := (k.commutes a).trans (j.commutes a).symm
    have ex : k x = j x :=
      fixed_x hm hi ha ox hr gx oy hf hd hv (k.restrictScalars K)
        (conjugate_values hh hj k j) (e ⟨y,hy⟩)
    let N : IntermediateField H L :=
      (k.toRingHom.eqLocusField j.toRingHom).toIntermediateField e
    have le : H⟮x⟯ ≤ N := adjoin_simple_le_iff.mpr ex
    rw [simple_eq gx H hh (Algebra.IsAlgebraic.isAlgebraic _)] at le
    exact DFunLike.ext _ _ fun a => le (show a ∈ (⊤ : IntermediateField H L) from trivial)
  rw [isPurelyInseparable_iff_finSepDegree_eq_one,
    Field.finSepDegree_eq_of_isAlgClosed H L M,Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => (eq a).trans (eq b).symm⟩,⟨j⟩⟩

private theorem power_cast (K : Type u) [Field K] (p : ℕ) [hp : ExpChar K p]
    (n : ℕ) (hn : p^n ≠ 1) : ((p^n : ℕ) : K) = 0 := by
  cases hp with
  | zero => simp at hn
  | prime h =>
    have nn : n ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.cast_pow,CharP.cast_eq_zero K p,zero_pow nn]

private theorem in_henselian (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ha : IsRankOne (Gamma A)) (ox : OutsideCompletion B K x) (hr : StrictMono r)
    (gx : GeneratedHensel B K x) (oy : OutsideCompletion B K y)
    (hf : Good K B y (aeval x f)) (hd : SlopeData B x f 1 d)
    (H : IntermediateField K L) (hh : Henselian (indV B H)) (hy : y ∈ H)
    [Algebra.IsAlgebraic H L] : x ∈ H := by
  have := purely hm hi ha ox hr gx oy hf hd H hh hy
  let p := ringExpChar H
  obtain ⟨n,b,he⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C H p x
  by_cases hn : p^n = 1
  · have e := minpoly.aeval H x
    rw [he,hn,pow_one,map_sub,aeval_X,aeval_C,sub_eq_zero] at e
    rw [e]
    exact b.property
  have hp : ExpChar K p := (algebraMap K H).expChar (algebraMap K H).injective p
  have mp := expChar_pow_pos H p n
  have eq := power_stage gx H hh (Algebra.IsAlgebraic.isAlgebraic _) mp he
  rw [eq] at hy
  exact False.elim (no_power hm hi ha ox hr gx oy hf hd mp (power_cast K p n hn) hy)

/-- Slope one suffices for generation of the rank-one henselization. -/
theorem slope_one : Laws.slope_one.{u} := by
  intro K L _ _ _ A B h hm hi ha r hr x gx ox y oy f d hf hd
  have := exchange gx (outside_trans hm hi ox) (outside_trans hm hi oy)
  let F := K⟮y⟯
  let H := (iSup (stage F B) : IntermediateField F L).restrictScalars K
  have hh : Henselian (indV B H) := stage_hens F gx.2.2.1
  have hy : y ∈ H := base_le F _ (mem_adjoin_simple_self K y)
  have : Algebra.IsAlgebraic H L := over_mem H hy
  have hx := in_henselian hm hi ha ox hr gx oy (good_of_above hr oy hf) hd H hh hy
  exact stage_full gx.2.2.1 (full_of_mem gx H hh hx)

end JointFoundations.FND03.Valued
