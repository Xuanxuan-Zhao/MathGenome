import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MixedReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FirstRecurrence

noncomputable section
open MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.FirstRecurrence
open scoped Classical
namespace FourVolumes.EQ01.MixedReduction
open FourVolumes.EQ01.MixedReduction.Spec

variable {d N : ℕ} {q : Fin N → ℕ}
variable {K : Type} [RCLike K]
variable {x : Fin d → K} {F : MixedRhs d q K} {g : MixedData d q K}

/-- Equality modulo the indicated time order, with all spatial coefficients. -/
def Through (n : ℕ) (v w : SeriesOver K d) : Prop :=
  ∀ a, a none < n → coeff a v = coeff a w

lemma Through.mul {n : ℕ} {v w u z : SeriesOver K d}
    (h : Through n v w) (k : Through n u z) : Through n (v*u) (w*z) := by
  intro a ha
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e := congrArg (fun b : Option (Fin d) →₀ ℕ => b none)
    (Finset.mem_antidiagonal.mp hp)
  simp only [Finsupp.add_apply] at e
  rw [h p.1 (by omega), k p.2 (by omega)]

lemma Through.pow {n : ℕ} {v w : SeriesOver K d}
    (h : Through n v w) (l : ℕ) : Through n (v^l) (w^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ l ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma throughSubst {I : Type} {n : ℕ} {v w : I → SeriesOver K d}
    (hv : HasSubst v) (hw : HasSubst w) (h : ∀ i, Through n (v i) (w i))
    (f : Scalar I K) : Through n (subst v f) (subst w f) := by
  have prod (m : I →₀ ℕ) (s : Finset I) :
      Through n (∏ i ∈ s, v i ^ m i) (∏ i ∈ s, w i ^ m i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact fun _ _ => rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ((h i).pow _).mul ih
  intro a ha
  rw [coeff_subst hv, coeff_subst hw]
  apply finsum_congr
  intro m
  unfold Finsupp.prod
  rw [prod m m.support a ha]

def integralTime (v : SeriesOver K d) : SeriesOver K d :=
  fun a => coeff (a - Finsupp.single none 1) v / (a none : K)

lemma integralZero (v : SeriesOver K d) (a : Option (Fin d) →₀ ℕ) (ha : a none = 0) :
    coeff a (integralTime v) = 0 := by simp [coeff_apply, integralTime, ha]

lemma integralDiff (v : SeriesOver K d) : diff none (integralTime v) = v := by
  ext a
  rw [diff, coeff_pderiv]
  simp only [coeff_apply, integralTime, add_tsub_cancel_right, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero (a none))

lemma throughIntegral {n : ℕ} {v w : SeriesOver K d} (h : Through n v w) :
    Through (n+1) (integralTime v) (integralTime w) := by
  intro a ha
  by_cases e : a none = 0
  · rw [integralZero _ _ e, integralZero _ _ e]
  obtain ⟨b,rfl⟩ := predIndex a e
  apply coeffStep none
  rw [integralDiff, integralDiff]
  exact h b (by simpa using ha)

lemma commute {D : Type} (i j : D) (v : Scalar D K) :
    diff i (diff j v) = diff j (diff i v) := by
  by_cases h : i = j
  · rw [h]
  ext a
  simp only [diff, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h), add_zero, add_right_comm a (Finsupp.single i 1)]
  ring

lemma permDiff {D : Type} {l m : List D} (p : l.Perm m) (v : Scalar D K) :
    l.foldr diff v = m.foldr diff v := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (diff i) ih
  | swap i j l => exact commute j i _
  | trans _ _ h k => exact h.trans k

lemma spatialAdd (a : A d) (i : Fin d) (v : SeriesOver K d) :
    spatial (a + Finsupp.single i 1) v = diff (some i) (spatial a v) := by
  have hp : ((a + Finsupp.single i 1).toMultiset.toList.map some).Perm
      (some i :: a.toMultiset.toList.map some) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, ← Multiset.cons_coe, ← Multiset.map_coe]
    simp [add_comm]
  simpa [List.foldr_map, spatial, Function.comp_def] using permDiff hp v

@[simp] lemma spatialZero (v : SeriesOver K d) : spatial 0 v = v := by simp [spatial]

lemma spatialTime (a : A d) (v : SeriesOver K d) :
    diff none (spatial a v) = spatial a (diff none v) := by
  unfold spatial
  induction a.toMultiset.toList with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, commute none (some i), ih]

lemma jetEq (r : MixedJet d q) (v : SeriesOver K d) :
    mixedDiff (jetIndex r) v = spatial (alpha r) ((diff none)^[r.2.val.1.val] v) := by
  have he : jetIndex r = (alpha r).mapDomain some +
      Finsupp.single none r.2.val.1.val := by
    ext i
    cases i with
    | none => rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        zero_add, Finsupp.single_eq_same]; rfl
    | some i =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective _),
        Finsupp.single_eq_of_ne (by simp), add_zero]
      rfl
  have hp : (jetIndex r).toMultiset.toList.Perm
      (((alpha r).toMultiset.toList.map some) ++ List.replicate r.2.val.1.val none) := by
    apply Multiset.coe_eq_coe.mp
    rw [he]
    rw [← Multiset.coe_add, ← Multiset.map_coe]
    have rep (n : ℕ) : (List.replicate n (none : Option (Fin d)) : Multiset (Option (Fin d))) = n • {none} := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, ← Multiset.cons_coe, ih, succ_nsmul, add_comm]; simp
    simp only [rep, Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.toMultiset_add, Finsupp.toMultiset_single]
  have hr (n : ℕ) : (List.replicate n (none : Option (Fin d))).foldr diff v =
      (diff none)^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
  simpa only [List.foldr_append, hr, List.foldr_map, Function.comp_def, spatial, mixedDiff]
    using permDiff hp v

lemma sliceDiff (v : SeriesOver K d) (i : Fin d) :
    slice 0 (diff (some i) v) = diff i (slice 0 v) := by
  ext a
  change coeff (idx 0 a) (pderiv (some i) v) = coeff a (pderiv i (slice 0 v))
  rw [coeff_pderiv, coeff_pderiv, idx_some]
  have e : idx 0 a + Finsupp.single (some i) 1 = idx 0 (a + Finsupp.single i 1) := by
    ext j
    cases j <;> simp [Finsupp.single_apply]
  rw [e]
  rfl

lemma traceSpatial {v : SeriesOver K d} {f : (Fin d → K) → K} (hf : AnalyticAt K f x)
    (hv : slice 0 v = taylor x f) (a : A d) :
    slice 0 (spatial a v) = taylor x (mixedPartial a f) := by
  unfold spatial mixedPartial
  induction a.toMultiset.toList with
  | nil => exact hv
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, sliceDiff, ih, taylorDiff (analyticFold hf l)]

lemma readEq {v : FamilyOver K d q} {j : Fin N} {l : Fin (q j)} {w : SeriesOver K d}
    (hv : ∀ a (e : a.degree + l.val < q j), v ⟨j,l,a,e⟩ = spatial a w)
    (a : A d) (h : a.degree + l.val ≤ q j) :
    readJet v j l a h = spatial a w := by
  unfold readJet
  split
  · apply hv
  · dsimp only
    rw [hv, ← spatialAdd]
    exact congrArg (fun b => spatial b w) (Exists.choose_spec (Exists.choose_spec
      (splitIndex a (by intro e; subst a; simp_all)))).symm

lemma readAgree {v w : FamilyOver K d q} {n : ℕ} (hw : ∀ r, Through n (v r) (w r))
    (j : Fin N) (l : Fin (q j)) (a : A d) (e : a.degree + l.val ≤ q j) :
    Through n (readJet v j l a e) (readJet w j l a e) := by
  unfold readJet
  split
  · apply hw
  · intro b hb
    dsimp only [diff]
    rw [coeff_pderiv, coeff_pderiv, hw _ _ (by simpa)]

lemma rhsAgree {v w : FamilyOver K d q} {n : ℕ} (hw : ∀ r, Through n (v r) (w r))
    (hv : ∀ r, constantCoeff (jets v r) = mixedInitial q g x r)
    (hu : ∀ r, constantCoeff (jets w r) = mixedInitial q g x r) (r : Lower d q) :
    Through n (rhs x F g v r) (rhs x F g w r) := by
  unfold rhs
  split
  · apply readAgree hw
  · apply throughSubst
    · apply hasSubst_of_constantCoeff_zero
      rintro (i|i) <;> simp [hv]
    · apply hasSubst_of_constantCoeff_zero
      rintro (i|i) <;> simp [hu]
    rintro (i|i) b hb
    · rfl
    simp only [Sum.elim_inr, map_sub]
    rw [show coeff b (jets v i) = coeff b (jets w i) from readAgree hw _ _ _ _ b hb]

def extend (f : Scalar (Fin d) K) : SeriesOver K d := fun a =>
  if a none = 0 then coeff (Finsupp.equivFunOnFinite.symm (fun i => a (some i))) f else 0

lemma extendTrace (f : Scalar (Fin d) K) : slice 0 (extend f) = f := by
  ext a
  change coeff (idx 0 a) (extend f) = _
  simp [coeff_apply, extend]

lemma extendTime (f : Scalar (Fin d) K) : diff none (extend f) = 0 := by
  ext a
  rw [diff, coeff_pderiv, map_zero]
  simp [coeff_apply, extend]

def seed (x : Fin d → K) (g : MixedData d q K) (r : Lower d q) : SeriesOver K d :=
  spatial r.2.2.val (extend (taylor x (g r.1 r.2.1)))

lemma seedTrace (h : MixedAnalytic q x F g) (r : Lower d q) :
    slice 0 (seed x g r) = taylor x (data g r) :=
  traceSpatial (h.2.1 _ _) (extendTrace _) _

lemma seedConst (h : MixedAnalytic q x F g) (r : MixedJet d q) :
    constantCoeff (jets (seed x g) r) = mixedInitial q g x r := by
  unfold jets
  rw [readEq (w := extend (taylor x (g r.1 r.2.val.1))) (fun _ _ => rfl)]
  have tr := traceSpatial (h.2.1 r.1 r.2.val.1) (extendTrace _) (alpha r)
  have e : idx 0 (0 : A d) = 0 := by ext i; cases i <;> rfl
  rw [← coeff_zero_eq_constantCoeff, ← e]
  exact (congrArg (coeff 0) tr).trans (by rw [coeff_zero_eq_constantCoeff, coeffTaylorZero]; rfl)

lemma traceAgree {v w : SeriesOver K d} (e : slice 0 v = slice 0 w) : Through 1 v w := by
  intro a ha
  let b := Finsupp.equivFunOnFinite.symm (fun i => a (some i))
  have he : a = idx 0 b := by
    ext i
    cases i with
    | none => rw [idx_none]; omega
    | some => rfl
  rw [he]
  exact congrArg (coeff b) e

lemma timeExt {v w : SeriesOver K d} (e : slice 0 v = slice 0 w)
    (h : diff none v = diff none w) : v = w := by
  ext a
  by_cases ha : a none = 0
  · exact traceAgree e a (by omega)
  obtain ⟨b,rfl⟩ := predIndex a ha
  apply coeffStep none
  rw [h]

def update (x : Fin d → K) (F : MixedRhs d q K) (g : MixedData d q K)
    (v : FamilyOver K d q) (r : Lower d q) :=
  seed x g r + integralTime (rhs x F g v r)

lemma updateTrace (v : FamilyOver K d q) (r : Lower d q) :
    slice 0 (update x F g v r) = slice 0 (seed x g r) := by
  ext a
  change coeff (idx 0 a) (seed x g r + integralTime (rhs x F g v r)) = coeff (idx 0 a) (seed x g r)
  rw [map_add, integralZero _ _ rfl, add_zero]

lemma updateDiff (v : FamilyOver K d q) (r : Lower d q) :
    diff none (update x F g v r) = rhs x F g v r := by
  unfold update seed
  rw [show ∀ a b : SeriesOver K d, diff none (a+b) = diff none a + diff none b from
    fun a b => map_add (pderiv none) a b, spatialTime, extendTime, integralDiff]
  have ez (a : A d) : spatial a (0 : SeriesOver K d) = 0 := by
    unfold spatial
    induction a.toMultiset.toList with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ih]; exact map_zero (pderiv _)
  rw [ez, zero_add]

lemma reducedUnique (h : MixedAnalytic q x F g) : ∃! v, Reduced x F g v := by
  let T := update x F g
  let s := seed x g
  let Good := fun v : FamilyOver K d q => ∀ r, slice 0 (v r) = slice 0 (s r)
  have tg (v) : Good (T v) := updateTrace _
  have gc {v} (hv : Good v) : ∀ r, constantCoeff (jets v r) = mixedInitial q g x r := by
    intro r
    rw [← seedConst h r, ← coeff_zero_eq_constantCoeff]
    exact readAgree (fun i => traceAgree (hv i)) _ _ _ _ 0 (by simp)
  have gain {v w} (hv : Good v) (hw : Good w) {n : ℕ}
      (e : ∀ r, Through n (v r) (w r)) : ∀ r, Through (n+1) (T v r) (T w r) := by
    intro r a ha
    dsimp only [T, update]
    rw [map_add, map_add, throughIntegral (rhsAgree (F := F) e (gc hv) (gc hw) r) a ha]
  have iffFix (v) : Reduced x F g v ↔ T v = v := by
    constructor
    · intro hv
      funext r
      exact timeExt ((tg v r).trans ((seedTrace h r).trans (hv.1 r).symm))
        ((updateDiff v r).trans (hv.2.2 r).symm)
    · intro he
      have hv : Good v := he ▸ tg v
      refine ⟨fun r => (hv r).trans (seedTrace h r), gc hv, fun r => ?_⟩
      exact (congrArg (diff none) (congrFun he.symm r)).trans (updateDiff v r)
  let z (n : ℕ) := T^[n] s
  have zs (n) : z (n+1) = T (z n) := Function.iterate_succ_apply' _ _ _
  have zg (n) : Good (z n) := by
    cases n with
    | zero => exact fun _ => rfl
    | succ n => rw [zs]; apply tg
  have stable (n m : ℕ) (hm : n ≤ m) : ∀ r, Through n (z m r) (z n r) := by
    induction n generalizing m with
    | zero => exact fun _ _ e => False.elim (Nat.not_lt_zero _ e)
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [zs, zs n]
        exact gain (zg m) (zg n) (ih m (by omega))
  let v : FamilyOver K d q := fun r a => coeff a (z (a none + 1) r)
  have va (n) : ∀ r, Through n (v r) (z n r) := by
    intro r a ha
    exact (stable (a none + 1) n ha r a (Nat.lt_succ_self _)).symm
  have vg : Good v := by
    intro r
    ext a
    exact (va 1 r (idx 0 a) (by simp)).trans (congrArg (coeff a) (zg 1 r))
  have fixed : T v = v := by
    funext r
    ext a
    have e := gain vg (zg (a none)) (va (a none)) r a (Nat.lt_succ_self _)
    rw [← zs] at e
    exact e
  refine ⟨v, (iffFix v).mpr fixed, ?_⟩
  intro w hw
  have ew := (iffFix w).mp hw
  have wg : Good w := ew ▸ tg w
  have eq (n : ℕ) : ∀ r, Through n (w r) (v r) := by
    induction n with
    | zero => exact fun _ _ e => False.elim (Nat.not_lt_zero _ e)
    | succ n ih =>
      have e := gain wg vg ih
      rwa [ew, fixed] at e
  funext r
  ext a
  exact eq (a none + 1) r a (Nat.lt_succ_self _)

def pureVar (v : FamilyOver K d q) (j : Fin N) (l : Fin (q j)) : SeriesOver K d :=
  v ⟨j,l,0,by simp⟩

lemma pureNext {v : FamilyOver K d q} (hv : Reduced x F g v) (j : Fin N)
    (l : Fin (q j)) (e : l.val + 1 < q j) :
    diff none (pureVar v j l) = pureVar v j ⟨_,e⟩ := by
  unfold pureVar
  rw [hv.2.2]
  simp [rhs, e, readJet]

lemma pureEq (h : MixedAnalytic q x F g) {v : FamilyOver K d q} (hv : Reduced x F g v)
    (j : Fin N) (l : Fin (q j)) :
    pureVar v j l = (diff none)^[l.val] (base h.1 v j) := by
  rcases l with ⟨l,hl⟩
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← pureNext hv j ⟨l, by omega⟩ hl, ih, Function.iterate_succ_apply']

lemma constraint (h : MixedAnalytic q x F g) {v : FamilyOver K d q} (hv : Reduced x F g v)
    (j : Fin N) (l : Fin (q j)) :
    ∀ a : A d, ∀ e : a.degree + l.val < q j,
      v ⟨j,l,a,e⟩ = spatial a (pureVar v j l) := by
  intro a e
  by_cases hl : l.val + 1 < q j
  · apply timeExt
    · rw [hv.1]
      exact (traceSpatial (h.2.1 j l) (show slice 0 (pureVar v j l) = taylor x (g j l) by
        unfold pureVar
        rw [hv.1]
        simp [data, mixedPartial]) a).symm
    · rw [hv.2.2, spatialTime, pureNext hv j l hl]
      unfold rhs
      rw [dite_eq_left hl]
      exact readEq (constraint h hv j ⟨_,hl⟩) _ _
  · have ha : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    subst a
    rw [spatialZero]
    rfl
termination_by q j - l.val
decreasing_by omega

lemma recover (h : MixedAnalytic q x F g) {v : FamilyOver K d q} (hv : Reduced x F g v) :
    v = prolong q (base h.1 v) := by
  funext r
  exact (constraint h hv _ _ _ r.2.2.property).trans
    (congrArg (spatial _) (pureEq h hv _ _))

lemma jetsProlong (u : Fin N → SeriesOver K d) (r : MixedJet d q) :
    jets (prolong q u) r = mixedDiff (jetIndex r) (u r.1) := by
  rw [jetEq]
  exact readEq (fun _ _ => rfl) _ _

lemma prolongForward (h : MixedAnalytic q x F g) {u : Fin N → SeriesOver K d}
    (hu : MixedFormal q x F g u) : Reduced x F g (prolong q u) := by
  refine ⟨fun r => traceSpatial (h.2.1 _ _) (hu.1 _ _) _, ?_, ?_⟩
  · intro r
    rw [jetsProlong]
    exact hu.2.1 r
  intro r
  change diff none (spatial _ _) = _
  rw [spatialTime]
  unfold rhs
  split
  next e =>
    rw [← Function.iterate_succ_apply' (diff (none : Option (Fin d)) : SeriesOver K d → SeriesOver K d)]
    exact (readEq (v := prolong q u) (w := (diff none)^[r.2.1.val+1] (u r.1))
      (fun _ _ => rfl) _ _).symm
  next e =>
    have he := r.2.2.property
    have ha : r.2.2.val = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    have ht : r.2.1.val.succ = q r.1 := by omega
    rw [ha, spatialZero, ← Function.iterate_succ_apply' (diff (none : Option (Fin d)) : SeriesOver K d → SeriesOver K d), ht, hu.2.2, funext (jetsProlong u)]

lemma prolongBack (h : MixedAnalytic q x F g) {u : Fin N → SeriesOver K d}
    (hv : Reduced x F g (prolong q u)) : MixedFormal q x F g u := by
  refine ⟨?_, ?_, ?_⟩
  · intro j l
    have e := hv.1 ⟨j,l,0,by simp⟩
    simpa only [prolong, spatialZero, data, mixedPartial, Finsupp.toMultiset_zero,
      Multiset.toList_zero, List.foldr_nil] using e
  · intro r
    exact (congrArg constantCoeff (jetsProlong u r).symm).trans (hv.2.1 r)
  intro j
  have hj := h.1 j
  let l : Fin (q j) := ⟨q j - 1, by omega⟩
  have hl : l.val.succ = q j := by dsimp [l]; omega
  have e := hv.2.2 ⟨j,l,0,by simp⟩
  dsimp only [prolong, rhs] at e
  rw [spatialZero, ← Function.iterate_succ_apply' (diff (none : Option (Fin d)) : SeriesOver K d → SeriesOver K d), dite_eq_right (by omega), hl] at e
  rw [e]
  rw [funext (jetsProlong u)]

lemma leftInverse (hq : ∀ j, 0 < q j) (u : Fin N → SeriesOver K d) :
    base hq (prolong q u) = u := by
  funext j
  exact spatialZero _

theorem reductionOver (K : Type) [RCLike K] :
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → K) (F : MixedRhs d q K)
    (g : MixedData d q K) (h : MixedAnalytic q x F g),
    (∃! u, MixedFormal q x F g u) ∧
    (∃! v, Reduced x F g v) ∧
    (∀ u, MixedFormal q x F g u → Reduced x F g (prolong q u)) ∧
    ∀ v, Reduced x F g v → MixedFormal q x F g (base h.1 v) ∧
      v = prolong q (base h.1 v) ∧
      ∀ r, jets v r = mixedDiff (jetIndex r) (base h.1 v r.1) := by
  intro d N q x F g h
  have unique := reducedUnique h
  have back (v) (hv : Reduced x F g v) : MixedFormal q x F g (base h.1 v) :=
    prolongBack h (by rw [← recover h hv]; exact hv)
  refine ⟨?_, unique, fun _ => prolongForward h, fun v hv =>
    ⟨back v hv, recover h hv, fun r => ?_⟩⟩
  · obtain ⟨v,hv,hu⟩ := unique
    refine ⟨_, back v hv, fun w hw => ?_⟩
    exact (leftInverse h.1 w).symm.trans
      (congrArg (base h.1) (hu _ (prolongForward h hw)))
  · exact (congrArg (fun w => jets w r) (recover h hv)).trans (jetsProlong _ r)

theorem reduction : Spec.reductionType := reductionOver ℝ

theorem complexReduction : Spec.complexReductionType := reductionOver ℂ

end FourVolumes.EQ01.MixedReduction
