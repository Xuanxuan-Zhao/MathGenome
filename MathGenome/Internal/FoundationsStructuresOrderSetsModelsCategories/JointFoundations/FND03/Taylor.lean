import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Taylor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField LinearOrderedAddCommGroupWithTop
open private transport_lt transport_eq immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private prod_approx ratio_unit from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PseudoLimits
open private closed_of_hens relative_le base_le from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
universe u v w
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

-- Cofinal counterexamples would form a pseudo-convergent family. Maximality
-- excludes algebraic pseudo-limits, so every root separates from this family.
private theorem close_closed [IsAlgClosed L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hm : AlgebraicallyMaximal A)
    (x : L) (f : K[X]) (hf : f ≠ 0) :
    CloseTo B x fun c : K =>
      value B (aeval x f) < value B (aeval x f - algebraMap K L (f.eval c)) := by
  classical
  let e := algebraMap K L
  let r := fun a : K => value B (x - e a)
  let bad := fun c : K => ¬ value B (aeval x f) < value B (aeval x f - e (f.eval c))
  by_contra hn
  unfold CloseTo at hn
  push Not at hn
  have hb : ∀ a : K, ∃ b : Subtype bad, r a < r b := by
    intro a
    obtain ⟨b,lt,le⟩ := hn a
    exact ⟨⟨b,not_lt.mpr le⟩,lt⟩
  choose b hb' using hb
  obtain ⟨I,o,ne,_,nm,d',mono,co⟩ := cofinal_family (fun a : K => r (b a))
    (fun a => ⟨b a,hb' (b a)⟩)
  let d := b ∘ d'
  let c := fun i => (d i).val
  let γ := fun i => r (c i)
  have hc : PseudoConvergent B (e ∘ c) γ := by
    refine ⟨mono,?_⟩
    intro i j hij
    have lt : value B (x - e (c i)) < value B (x - e (c j)) := mono hij
    simp only [Function.comp_apply]
    rw [show e (c j) - e (c i) = x - e (c i) - (x - e (c j)) by abel,
      value_sub_eq_min B _ _ lt.ne, min_eq_left lt.le]
  have hnob : ∀ a : K, ¬ PseudoLimit B (e ∘ c) γ (e a) := by
    intro a ha
    have lt := hb' a
    obtain ⟨i,hi⟩ := co a
    have l : value B (x - e a) < value B (x - e (c i)) := lt.trans hi
    have eq := value_sub_eq_min B _ _ l.ne
    rw [sub_sub_sub_cancel_left, min_eq_left l.le, ← neg_sub, value_neg] at eq
    exact l.ne (eq.symm.trans (ha i))
  have noalg : ¬ ∃ z, IsAlgebraic K z ∧ PseudoLimit B (e ∘ c) γ z := by
    intro hex
    obtain ⟨z,_,_,_,_,hnz,ha,k,hi⟩ := algebraic_pseudo_limit h c γ hc hnob hex
    apply hnz
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨a,ha'⟩ := hm _ _ k ha hi (⟨y,hy⟩ : K⟮z⟯)
    exact IntermediateField.mem_bot.mpr ⟨a,congrArg K⟮z⟯.val ha'⟩
  let p := f.map e
  have hpn : p ≠ 0 := by simp [p,hf]
  have hs : ∀ a ∈ p.roots, ¬ PseudoLimit B (e ∘ c) γ a := by
    intro a ha hl
    apply noalg
    refine ⟨a,⟨f,hf,?_⟩,hl⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots hpn).mp ha
  obtain ⟨i,hi,hi'⟩ := (prod_approx hc (show PseudoLimit B (e ∘ c) γ x from fun _ => rfl)
    p.roots hs).exists
  apply (d i).property
  change value B (aeval x f) < value B (aeval x f - e (f.eval (c i)))
  have he : e (f.eval (c i)) = p.eval (e (c i)) := by
    unfold e p
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← eval_map_algebraMap]
  have hlead := leadingCoeff_ne_zero.mpr hpn
  have hy : e (f.eval (c i)) ≠ 0 := by
    rw [he, (IsAlgClosed.splits p).eval_eq_prod_roots]
    exact mul_ne_zero hlead hi
  have ht : 0 < value B (aeval x f / e (f.eval (c i)) - 1) := by
    rw [he, ← eval_map_algebraMap, (IsAlgClosed.splits p).eval_eq_prod_roots,
      (IsAlgClosed.splits p).eval_eq_prod_roots, mul_div_mul_left _ _ hlead]
    exact hi'
  have hv := ratio_unit ht
  rw [div_sub_one hy, value_div, LinearOrderedAddCommGroupWithTop.sub_pos] at ht
  have eq : value B (aeval x f) = value B (e (f.eval (c i))) := by
    conv => lhs; rw [← div_mul_cancel₀ (aeval x f) hy, value_mul, hv, zero_add]
  rw [eq]
  exact ht.resolve_right (mt (value_eq_top_iff B _).mp hy)

private theorem eq_of_better {x y : L} (h : value B x < value B (x-y)) :
    value B y = value B x := by
  simpa using (value_sub_eq_min B x (x-y) h.ne).trans (min_eq_left h.le)

theorem close_polynomial : Laws.close_polynomial.{u} := by
  intro K L _ _ _ A B h hm hi x hx f hf
  let M := AlgebraicClosure L
  let e := algebraMap L M
  obtain ⟨V,hV⟩ := exists_extension B e
  have k : IsValuedEmbedding A V (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K L M]
    exact embedding_comp h hV
  obtain ⟨a,ha⟩ := close_closed k hm (e x) f hf
  refine ⟨a,fun c hc => ?_⟩
  have ht := (transport_lt hV _ _).mpr hc
  simp only [map_sub, show ∀ y, e (algebraMap K L y) = algebraMap K M y from
    fun y => (IsScalarTower.algebraMap_apply K L M y).symm] at ht
  have he := ha c ht
  have lt : value B (aeval x f) < value B (aeval x f - algebraMap K L (f.eval c)) := by
    rw [← transport_lt hV, map_sub]
    unfold e at *
    rwa [aeval_algebraMap_apply M, IsScalarTower.algebraMap_apply K L M] at he
  exact ⟨eq_of_better lt,lt⟩

private def near (K : Type u) [Field K] [Algebra K L] (B : ValuationSubring L) (x : L) :
    Filter K where
  sets := {s | CloseTo B x (· ∈ s)}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨a,ha⟩ h
    exact ⟨a,fun c hc => h (ha c hc)⟩
  inter_sets := by
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    rcases le_total (value B (x - algebraMap K L a)) (value B (x - algebraMap K L b)) with l|l
    · exact ⟨b,fun c hc => ⟨ha c (l.trans_lt hc),hb c hc⟩⟩
    · exact ⟨a,fun c hc => ⟨ha c hc,hb c (l.trans_lt hc)⟩⟩

private theorem finite_gamma {x : L} (hx : Transcendental K x) (c : K) :
    value B (x - algebraMap K L c) ≠ ⊤ := by
  rw [Ne,value_eq_top_iff,_root_.sub_eq_zero]
  exact fun e => hx (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem finite_beta {x : L} (hx : Transcendental K x) {f : K[X]} (hf : f ≠ 0) :
    value B (aeval x f) ≠ ⊤ :=
  mt (value_eq_top_iff B _).mp (fun he => hx ⟨f,hf,he⟩)


private theorem finite_mult {a : WithTop (Gamma B)} (ha : a ≠ ⊤) (i : ℕ) :
    i • a ≠ ⊤ := by
  obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.mp ha
  rw [← WithTop.coe_nsmul]
  exact WithTop.coe_ne_top

-- Once the smaller slope is weakly below the other, it stays strictly below.
private theorem crossing {x : L} (hx : Transcendental K x) (f : K[X]) {i j : ℕ}
    (ij : i < j) (hj : hasseDeriv j f ≠ 0) :
    (∀ᶠ c in near K B x, taylorValue B x f i c < taylorValue B x f j c) ∨
    (∀ᶠ c in near K B x, taylorValue B x f j c < taylorValue B x f i c) := by
  by_cases h : ∃ a, taylorValue B x f i a ≤ taylorValue B x f j a
  · obtain ⟨a,ha⟩ := h
    left
    refine ⟨a,fun c hc => ?_⟩
    change taylorValue B x f i c < taylorValue B x f j c
    unfold taylorValue at *
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij.le
    rw [add_nsmul, add_comm (i • _), ← add_assoc,
      add_le_add_iff_left_of_ne_top (finite_mult (finite_gamma hx a) i)] at ha
    rw [add_nsmul, add_comm (i • _), ← add_assoc,
      add_lt_add_iff_left_of_ne_top (finite_mult (finite_gamma hx c) i)]
    apply ha.trans_lt
    apply (add_lt_add_iff_right_of_ne_top (finite_beta hx hj)).mpr
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (finite_gamma (B := B) hx a)
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (finite_gamma (B := B) hx c)
    rw [← hu,← hv,← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_lt_coe]
    rw [← hu,← hv,WithTop.coe_lt_coe] at hc
    exact nsmul_lt_nsmul_right (by omega) hc
  · exact Or.inr (Eventually.of_forall fun c => lt_of_not_ge fun e => h ⟨c,e⟩)

private theorem least_slope {x : L} (hx : Transcendental K x) (f : K[X])
    (s : Finset ℕ) (hne : s.Nonempty) (hs : ∀ i ∈ s, hasseDeriv i f ≠ 0) :
    ∃ i ∈ s, ∀ᶠ c in near K B x, ∀ j ∈ s, j ≠ i →
      taylorValue B x f i c < taylorValue B x f j c := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,he⟩ := ih hn (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      have hai : a ≠ i := by rintro rfl; contradiction
      have cr : (∀ᶠ c in near K B x, taylorValue B x f i c < taylorValue B x f a c) ∨
          (∀ᶠ c in near K B x, taylorValue B x f a c < taylorValue B x f i c) := by
        rcases lt_or_gt_of_ne hai with l|l
        · exact (crossing hx f l (hs i (by simp [hi]))).symm
        · exact crossing hx f l (hs a (by simp))
      rcases cr with l|l
      · refine ⟨i,by simp [hi],?_⟩
        filter_upwards [he,l] with c hc hl j hj hj'
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact hl
        · exact hc j h hj'
      · refine ⟨a,by simp,?_⟩
        filter_upwards [he,l] with c hc hl j hj hj'
        by_cases e : j = i
        · rwa [e]
        exact hl.trans (hc j ((Finset.mem_insert.mp hj).resolve_left hj') e)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨a,by simp,Eventually.of_forall (by simp)⟩

private theorem val_pow (B : ValuationSubring L) (x : L) (i : ℕ) :
    value B (x^i) = i • value B x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,value_mul,ih,succ_nsmul]

private theorem higher_sum {a : WithTop (Gamma B)} (ha : a ≠ ⊤)
    (s : Finset ℕ) (t : ℕ → L) (ht : ∀ j ∈ s, a < value B (t j)) :
    a < value B (∑ j ∈ s, t j) := by
  induction s using Finset.induction_on with
  | empty => simpa using lt_top_iff_ne_top.mpr ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (ht i (by simp)) (ih fun j hj => ht j (by simp [hj]))).trans_le
      (value_add_ge B _ _)

private def indices (f : K[X]) := (Finset.range (f.natDegree + 1)).erase 0
private def term (x : L) (f : K[X]) (c : K) (i : ℕ) :=
  algebraMap K L ((hasseDeriv i f).eval c) * (x - algebraMap K L c)^i

private theorem expansion (x : L) (f : K[X]) (c : K) :
    aeval x f - algebraMap K L (f.eval c) = ∑ i ∈ indices f, term x f c i := by
  have he : aeval x f = ∑ i ∈ Finset.range (f.natDegree + 1), term x f c i := by
    rw [← eval_map_algebraMap, ← taylor_eval_sub (algebraMap K L c), ← map_taylor,
      eval_eq_sum_range,natDegree_map,natDegree_taylor]
    simp only [coeff_map,taylor_coeff,term]
  rw [he, ← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (f.natDegree + 1) by simp)]
  have h0 : term x f c 0 = algebraMap K L (f.eval c) := by simp [term,hasseDeriv_zero]
  rw [h0,add_sub_cancel_left]
  rfl

private theorem close_ev (h : IsValuedEmbedding A B (algebraMap K L))
    (hm : AlgebraicallyMaximal A) (hi : Immediate h) {x : L} (hx : Transcendental K x)
    {f : K[X]} (hf : f ≠ 0) :
    ∀ᶠ c in near K B x, value B (algebraMap K L (f.eval c)) = value B (aeval x f) ∧
        value B (aeval x f) < value B (aeval x f - algebraMap K L (f.eval c)) :=
  close_polynomial h hm hi x hx f hf

private theorem dominant (h : IsValuedEmbedding A B (algebraMap K L))
    (hm : AlgebraicallyMaximal A) (hi : Immediate h) {x : L} (hx : Transcendental K x)
    (f : K[X]) (hf : 0 < f.natDegree) :
    ∃ i : ℕ, 0 < i ∧ hasseDeriv i f ≠ 0 ∧
    ∀ᶠ c in near K B x,
      (∀ j : ℕ, 0 < j → j ≠ i → taylorValue B x f i c < taylorValue B x f j c) ∧
      value B (aeval x f - algebraMap K L (f.eval c)) = taylorValue B x f i c ∧
      taylorValue B x f i c < value B
        (aeval x f - algebraMap K L (f.eval c) - term x f c i) := by
  classical
  let s := (indices f).filter fun i => hasseDeriv i f ≠ 0
  have hn : s.Nonempty := by
    have hfn : f ≠ 0 := by rintro rfl; simp at hf
    exact ⟨f.natDegree,by simp [s,indices,hf.ne',hasseDeriv_natDegree_eq_C,hfn]⟩
  obtain ⟨i,his,he⟩ := least_slope (B := B) hx f s hn (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨hidx,hni⟩ := Finset.mem_filter.mp his
  refine ⟨i,Nat.pos_of_ne_zero (Finset.mem_erase.mp hidx).1,hni,?_⟩
  have ht : ∀ᶠ c in near K B x, ∀ j ∈ indices f,
      value B (term x f c j) = taylorValue B x f j c := by
    rw [eventually_all_finset]
    intro j _
    by_cases e : hasseDeriv j f = 0
    · exact Eventually.of_forall fun c => by simp [term,taylorValue,e]
    filter_upwards [close_ev h hm hi hx e] with c hc
    rw [term,value_mul,hc.1,val_pow,taylorValue]
  filter_upwards [he,ht] with c hc ht'
  have fin : taylorValue B x f i c ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨finite_beta hx hni,finite_mult (finite_gamma hx c) i⟩
  have hl : ∀ j : ℕ, 0 < j → j ≠ i → taylorValue B x f i c < taylorValue B x f j c := by
    intro j hj hji
    by_cases e : hasseDeriv j f = 0
    · simpa [taylorValue,e] using lt_top_iff_ne_top.mpr fin
    have le : j ≤ f.natDegree := le_of_not_gt fun l => e (hasseDeriv_eq_zero_of_lt_natDegree f j l)
    exact hc j (by simp [s,indices,hj.ne',e,Nat.lt_succ_of_le le]) hji
  have hr := higher_sum fin ((indices f).erase i) (term x f c) (by
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    rw [ht' j hj']
    exact hl j (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj').1) hne)
  refine ⟨hl,?_⟩
  rw [expansion, ← Finset.add_sum_erase _ _ hidx,add_sub_cancel_left]
  exact ⟨by rw [value_add_eq_min B _ _ (by rw [ht' i hidx]; exact hr.ne),
    ht' i hidx,min_eq_left hr.le],hr⟩

theorem taylor_slope : Laws.taylor_slope.{u} := by
  intro K L _ _ _ A B h hm hi x hx f hf
  obtain ⟨i,ip,ine,he⟩ := dominant h hm hi hx f hf
  refine ⟨i,ip,ine,?_,?_,immediate_improve h hi _ (fun e => hx ⟨_,ine,e⟩),?_⟩
  · exact he.mono fun _ hc => ⟨hc.2.1,hc.1⟩
  · intro b
    have hn : f - C b ≠ 0 := by
      intro e
      rw [_root_.sub_eq_zero.mp e,natDegree_C] at hf
      exact lt_irrefl _ hf
    exact (close_ev h hm hi hx hn).mono fun c hc => by
      have ht := hc.2
      rw [map_sub,aeval_C,eval_sub,eval_C,map_sub,sub_sub_sub_cancel_right] at ht
      exact ht
  · intro d hd
    change ∀ᶠ c in near K B x, _
    filter_upwards [he,close_ev h hm hi hx ine] with c hc hk
    let y := aeval x (hasseDeriv i f)
    let a := algebraMap K L ((hasseDeriv i f).eval c)
    let b := algebraMap K L d
    let t := x - algebraMap K L c
    have hab : value B y < value B (a-b) := by
      rw [show a-b = -(y-a) + (y-b) by abel]
      apply lt_of_lt_of_le _ (value_add_ge B _ _)
      rw [value_neg]
      exact lt_min hk.2 hd
    refine ⟨hab,?_⟩
    let D := aeval x f - algebraMap K L (f.eval c)
    change taylorValue B x f i c < value B (D - b * t^i)
    rw [show D - b * t^i = D - a * t^i + (a-b)*t^i by ring]
    apply lt_of_lt_of_le _ (value_add_ge B _ _)
    refine lt_min hc.2.2 ?_
    rw [value_mul,val_pow]
    exact (add_lt_add_iff_left_of_ne_top (finite_mult (finite_gamma hx c) i)).mpr hab

private theorem nat_unit {n : ℕ} (hn : (n : Residue A) ≠ 0) :
    value A (n : K) = 0 := by
  apply (residue_ne_zero_iff A _).mp
  have e := residue_integral A (n : A)
  rw [map_natCast] at e
  exact (show residue A (n : K) = n by simpa using e).symm ▸ hn

-- Apply the minimum formula to the derivative, using the Hasse composition law.
theorem taylor_linear_lt : Laws.taylor_linear_lt.{u} := by
  intro K L _ _ _ _ A B h hm hi x hx f j hj hu hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : 0 < k := by omega
  have eq : hasseDeriv k (hasseDeriv 1 f) = (k+1) • hasseDeriv (k+1) f := by
    rw [← LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,Nat.choose_succ_self_right]
  have hv : value B ((↑(k+1 : ℕ)) : L) = 0 := by
    have e := (transport_eq h _ 1).mpr ((nat_unit hu).trans (value_one A).symm)
    rwa [map_natCast,map_one,value_one] at e
  have hn' : hasseDeriv k (hasseDeriv 1 f) ≠ 0 := by
    rw [eq,nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (show k+1 ≠ 0 by omega)) hn
  have hp : 0 < (hasseDeriv 1 f).natDegree := by
    by_contra! l
    exact hn' (hasseDeriv_eq_zero_of_lt_natDegree _ _ (l.trans_lt hk))
  have hne : hasseDeriv 1 f ≠ 0 := by rintro he; rw [he,natDegree_zero] at hp; omega
  obtain ⟨i,_,_,he⟩ := dominant h hm hi hx _ hp
  change ∀ᶠ c in near K B x, _
  filter_upwards [he,close_ev h hm hi hx hne] with c hc hl
  have lt : value B (aeval x (hasseDeriv 1 f)) <
      taylorValue B x (hasseDeriv 1 f) k c := by
    have hlt := hl.2.trans_eq hc.2.1
    by_cases e : k = i
    · rwa [e]
    exact hlt.trans (hc.1 k hk e)
  rw [taylorValue,eq,map_nsmul,nsmul_eq_mul,value_mul,hv,zero_add] at lt
  rw [taylorValue,taylorValue,one_smul,succ_nsmul,← add_assoc]
  exact (add_lt_add_iff_left_of_ne_top (finite_gamma hx c)).mpr lt


section Recovery
variable {E : Type v} [Field E] [Algebra K E] {V : ValuationSubring E}
local notation "ρ" => IsLocalRing.residue

-- Remove the constant before scaling. The value at z is subtracted after lifting.
private theorem normalize_coeff (h : IsValuedEmbedding A V (algebraMap K E))
    (g : K[X]) (i : ℕ) (hi : 0 < i) (hn : g.coeff i ≠ 0)
    (hl : ∀ j : ℕ, 0 < j → j ≠ i → value A (g.coeff i) < value A (g.coeff j)) :
    ∃ p : V[X], p.map V.subtype =
      ((g - C (g.coeff 0)) * C (g.coeff i)⁻¹).map (algebraMap K E) ∧
      p.map (ρ V) = X^i := by
  let e := algebraMap K E
  let q := ((g - C (g.coeff 0)) * C (g.coeff i)⁻¹).map e
  have he : q.coeff i = 1 := by
    simp [q,coeff_C,hi.ne',hn]
  have hp (j : ℕ) (hj : j ≠ i) : 0 < value V (q.coeff j) := by
    by_cases h0 : j = 0
    · simp [q,h0]
    have lt := (transport_lt h _ _).mpr (hl j (Nat.pos_of_ne_zero h0) hj)
    rw [show q.coeff j = e (g.coeff j) / e (g.coeff i) by
      simp [q,coeff_C,h0,div_eq_mul_inv],value_div,LinearOrderedAddCommGroupWithTop.sub_pos]
    exact Or.inl lt
  have lift : q ∈ lifts V.subtype := by
    apply (lifts_iff_coeff_lifts q).mpr
    intro j
    refine ⟨⟨q.coeff j,?_⟩,rfl⟩
    by_cases hj : j = i
    · rw [hj,he]; exact one_mem V
    exact (mem_iff_value_nonneg V _).mpr (hp j hj).le
  obtain ⟨p,hp'⟩ := (mem_lifts _).mp lift
  refine ⟨p,hp',?_⟩
  ext j
  have eq : (p.coeff j : E) = q.coeff j := by rw [← hp',coeff_map]; rfl
  rw [coeff_map,coeff_X_pow]
  split
  next hj =>
    have e1 : p.coeff j = 1 := Subtype.ext (eq.trans (hj.symm ▸ he))
    rw [e1,map_one]
  next hj =>
    rw [IsLocalRing.residue_eq_zero_iff,mem_maximalIdeal_iff_value_pos,eq]
    exact hp j hj

private theorem eval_in_field (F : IntermediateField K E) {z : E} (hz : z ∈ F)
    (g : K[X]) : aeval z g ∈ F := by
  let y : F := ⟨z,hz⟩
  have he : F.val (aeval y g) = aeval z g := (aeval_algHom_apply F.val y g).symm
  exact he ▸ (show F.val (aeval y g) ∈ F from (aeval y g).property)

private theorem recover_root {z : E} (him : ImmediateIntermediate A V K⟮z⟯)
    (hz : value V z = 0) (g : K[X]) (i : ℕ) (hi : 0 < i) (hu : (i : Residue A) ≠ 0)
    (hn : g.coeff i ≠ 0)
    (hl : ∀ j : ℕ, 0 < j → j ≠ i → value A (g.coeff i) < value A (g.coeff j))
    (F : IntermediateField K E) (hf : Henselian (V.comap (algebraMap F E)))
    (hg : aeval z g ∈ F) : z ∈ F := by
  have h : IsValuedEmbedding A V (algebraMap K E) := by
    obtain ⟨k,_⟩ := him
    exact embedding_comp k (show IsValuedEmbedding (V.comap K⟮z⟯.val.toRingHom)
      V K⟮z⟯.val.toRingHom from extends_iff_comap.mpr rfl)
  obtain ⟨p,hp,hr⟩ := normalize_coeff h g i hi hn hl
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨a,ha⟩ := (immediate_criterion h K⟮z⟯).mp him z (mem_adjoin_simple_self K z) hz'
  have he := eq_of_better ha
  rw [hz] at ha he
  let x : V := ⟨z,(mem_iff_value_nonneg V z).mpr hz.ge⟩
  let c : V := ⟨algebraMap K E a,(mem_iff_value_nonneg V _).mpr he.ge⟩
  have hc := (residue_eq_iff V x c).mpr ha
  rw [residue_integral,residue_integral] at hc
  have hx : ρ V x ≠ 0 := by
    rw [← residue_integral,residue_ne_zero_iff]
    exact hz
  have hcast : (i : Residue V) ≠ 0 := by
    simpa using (map_ne_zero_iff (residueMap h) (residueMap h).injective).mpr hu
  have hev : V.subtype (p.eval x) ∈ F := by
    rw [← eval_map_apply,hp,eval_map_algebraMap,map_mul,map_sub,aeval_C,aeval_C]
    exact F.mul_mem (F.sub_mem hg (F.algebraMap_mem _)) (F.algebraMap_mem _)
  apply closed_of_hens (F := F) (B := V) hf
  refine ⟨p - C (p.eval x),c,x,?_,F.algebraMap_mem a,rfl,?_,hc,?_⟩
  · intro j
    have hpc : (p.coeff j : E) ∈ F := by
      change V.subtype (p.coeff j) ∈ F
      rw [← coeff_map,hp,coeff_map]
      exact F.algebraMap_mem _
    rw [coeff_sub,coeff_C]
    split
    · exact F.sub_mem hpc hev
    · exact F.sub_mem hpc F.zero_mem
  · rw [eval_sub,eval_C,sub_self]
  · rw [← eval_map_apply,← derivative_map,Polynomial.map_sub,hr,map_C,
      derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero hcast (pow_ne_zero _ hx)

theorem taylor_recovery : Laws.taylor_recovery.{u,v,w} := by
  intro K L _ _ _ A B hh z him hz g i hi hu hn hl H G hH hG
  have hzH : z ∈ H.restrictScalars K := base_le K⟮z⟯ H (mem_adjoin_simple_self K z)
  have hgG : aeval z g ∈ G.restrictScalars K :=
    base_le K⟮aeval z g⟯ G (mem_adjoin_simple_self K _)
  apply le_antisymm
  · apply relative_le hh hH hG.2.2.1
    exact adjoin_simple_le_iff.mpr
      (recover_root him hz g i hi hu hn hl (G.restrictScalars K) hG.2.2.1 hgG)
  · apply relative_le hh hG hH.2.2.1
    exact adjoin_simple_le_iff.mpr (eval_in_field _ hzH g)
end Recovery
end JointFoundations.FND03.Valued
