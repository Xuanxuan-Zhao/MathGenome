import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FinitePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProjectiveCellCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProjectiveDiagonalMatrix

noncomputable section
namespace IndexGeometry.TOP05.FinitePowers
open FinitePowersSpec Cohomology OrientationSpec IncidenceSpec Couples
open IndexGeometry.TOP05.Multiplicative
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {r : ℕ} {M : ProjectiveModel} {E : Theory.{0}}
  {n : Exp r} {Y : Stage n} {T : Term M E Y} {A : CoPage (pointCW M) E Y.G}

lemma layer_onto (h : Leading T A) (p q : ℤ) : Function.Surjective (j A.C p q) := by
  obtain ⟨L,b,_⟩ := h p q
  intro x
  obtain ⟨c,hc⟩ := b.2 x
  exact ⟨L c,hc⟩

lemma collapse_of_leading (h : Leading T A) (hs : AHSS.CoSecond A)
    (hl : AHSS.CoLimit A) : Collapse T := by
  refine ⟨A,hs,hl,h,(prove_construction A.C).2.2,?_⟩
  intro S t p b q w
  ext y
  obtain ⟨x,hx,rfl⟩ := (S.page t p q).onto y
  obtain ⟨z,rfl⟩ := layer_onto h p q x
  exact (S.cycles t p b q w _ hx).mpr (Bj z)

lemma injective_step {C : Couple.{0}} (h : ∀ p q, Function.Surjective (j C p q))
    (p q : ℤ) : Function.Injective (i C p q) := by
  obtain ⟨q,rfl⟩ : ∃ t : ℤ, q = t+1 := ⟨q-1,by omega⟩
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y,rfl⟩ := (ki x).mp hx
  exact (jk y).mpr (h p q y)

lemma injective_at {C : Couple.{0}} (h : ∀ p q, Function.Surjective (j C p q))
    (F : Target C) (p q : ℤ) : Function.Injective (F.f p q) := by
  obtain ⟨l,b⟩ := F.exhaustive q
  by_cases e : p ≤ l
  · exact (b p e).1
  have el : l ≤ p := by omega
  clear e
  obtain ⟨m,hm⟩ : ∃ m : ℕ, p = l + m := ⟨(p-l).toNat,by omega⟩
  clear el
  subst p
  induction m with
  | zero => rw [Nat.cast_zero, add_zero]; exact (b l le_rfl).1
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    intro x y he
    apply injective_step h _ q
    apply ih
    rw [F.compat,F.compat,he]

lemma range_mono {C : Couple.{0}} (F : Target C) {p b : ℤ} (h : p ≤ b) (q : ℤ) :
    (F.f b q).range ≤ (F.f p q).range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := Down.total h x
  exact ⟨y,F.down hy⟩

lemma target_transport {C : Couple.{0}} (L : Target C)
    (G : ℤ → Ab.{0}) (F : ∀ p q, C.D p q →+ G q) (h : L.A = G) (e : HEq L.f F) :
    (∀ p q x, F p q (i C p q x) = F (p+1) q x) ∧
    (∀ q, ∃ l, ∀ p ≤ l, Function.Bijective (F p q)) := by
  subst G
  cases eq_of_heq e
  exact ⟨L.compat,L.exhaustive⟩

abbrev wholeGroups (E : Theory.{0}) (Y : Stage n) : ℤ → Ab.{0} :=
  fun q => E.H q (obj Y)

def forgetHom (A : CoPage (pointCW M) E Y.G) (p q : ℤ) :
    A.C.D p q →+ wholeGroups E Y q :=
  (E.pull q (X := obj Y) (Y := (Y.G.Q p).obj) (AHSS.projection Y.G p)).comp
    (A.a p q).toAddMonoidHom

def filteredTarget (hl : AHSS.CoLimit A) : Target A.C := by
  let F := forgetHom A
  have prop : (∀ p q x, F p q (i A.C p q x) = F (p+1) q x) ∧
      (∀ q, ∃ l, ∀ p ≤ l, Function.Bijective (F p q)) ∧
      (∀ q, ∃ b, ∀ p ≥ b, ∀ x : A.C.D p q, x = 0) := by
    obtain ⟨f,hf,_,L,he,ha⟩ := hl
    have h : f = F := by funext p q; ext x; exact hf p q x
    subst f
    obtain ⟨a,b⟩ := target_transport L (wholeGroups E Y) F ha he
    exact ⟨a,b,L.bounded⟩
  exact ⟨wholeGroups E Y,F,prop.1,prop.2.1,prop.2.2⟩

def evalHom (T : Term M E Y) (q : ℤ) : Coeff M E n q →+ E.H q (obj Y) where
  toFun := evaluate T q
  map_zero' := by simp [evaluate]
  map_add' c d := by simp [evaluate,Finset.sum_add_distrib]

abbrev Block (M : ProjectiveModel) (E : Theory.{0}) (n : Exp r) (p q : ℤ) :=
  Layer n p → E.H (q-p) (pointCW M)

def blockSum (T : Term M E Y) (p q : ℤ) (c : Block M E n p q) :=
  ∑ a : Layer n p, T (powers a.val) q (q-p) (by rw [a.property, sub_add_cancel]) (c a)

lemma block_in_range (T : Term M E Y) (p q : ℤ) (c : Block M E n p q) :
    blockSum T p q c ∈ (evalHom T q).range := by
  apply AddSubgroup.sum_mem
  intro a _
  obtain ⟨a,ha⟩ := a
  subst p
  refine ⟨Pi.single a (c ⟨a,rfl⟩),?_⟩
  change evaluate T q _ = _
  unfold evaluate
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ h
    rw [Pi.single_eq_of_ne h,map_zero]
  · simp

lemma eval_surjective (h : Leading T A) (hl : AHSS.CoLimit A) (q : ℤ) :
    Function.Surjective (evaluate T q) := by
  let F := filteredTarget hl
  obtain ⟨b,hb⟩ := F.bounded q
  have aux (m : ℕ) (p : ℤ) (hp : b ≤ p + m) (x : A.C.D p q) :
      F.f p q x ∈ (evalHom T q).range := by
    induction m generalizing p with
    | zero =>
      rw [hb p (by omega) x,map_zero]
      exact AddSubgroup.zero_mem _
    | succ m ih =>
      obtain ⟨L,bj,e⟩ := h p q
      obtain ⟨c,hc⟩ := bj.2 (j A.C p q x)
      change j A.C p q (L c) = _ at hc
      obtain ⟨y,hy⟩ := (ij (x - L c)).mp (by rw [map_sub,hc,sub_self])
      have eq : x = i A.C p q y + L c := by rw [hy,sub_add_cancel]
      rw [eq,map_add,F.compat]
      apply AddSubgroup.add_mem
      · exact ih (p+1) (by omega) y
      · change forgetRel A p q (L c) ∈ (evalHom T q).range
        rw [e]
        exact block_in_range T p q c
  intro z
  obtain ⟨l,he⟩ := F.exhaustive q
  obtain ⟨x,hx⟩ := (he l le_rfl).2 z
  have hz := aux (b-l).toNat l (by omega) x
  rw [hx] at hz
  exact hz

def restrictBlock {q : ℤ} (c : Coeff M E n q) (p : ℤ) : Block M E n p q :=
  fun a => by rw [← a.property]; exact c a.val

def weights (n : Exp r) := Finset.univ.image (fun a : Box n => weight (powers a))

lemma by_weight (T : Term M E Y) (q : ℤ) (c : Coeff M E n q) :
    evaluate T q c = ∑ p ∈ weights n, blockSum T p q (restrictBlock c p) := by
  unfold evaluate
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Box n => weight (powers a))
    (t := weights n) (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_subtype _ (p := fun a : Box n => weight (powers a) = p) (by simp)]
  apply Finset.sum_congr rfl
  rintro ⟨a,ha⟩ _
  subst p
  rfl

lemma eval_injective (h : Leading T A) (hl : AHSS.CoLimit A) (q : ℤ) :
    Function.Injective (evaluate T q) := by
  let F := filteredTarget hl
  change Function.Injective (evalHom T q)
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  change evaluate T q c = 0 at hc
  rw [by_weight] at hc
  let s := (weights n).filter fun p => restrictBlock c p ≠ 0
  have empty : ¬ s.Nonempty := by
    intro hs
    let p := s.min' hs
    have hp : p ∈ s := Finset.min'_mem _ _
    have hne := (Finset.mem_filter.mp hp).2
    obtain ⟨L,bj,e⟩ := h p q
    have hr : (∑ k ∈ (weights n).erase p, blockSum T k q (restrictBlock c k)) ∈
        (F.f (p+1) q).range := by
      apply AddSubgroup.sum_mem
      intro k hk
      obtain ⟨hne',hk'⟩ := Finset.mem_erase.mp hk
      by_cases hz : restrictBlock c k = 0
      · rw [hz]
        simp [blockSum]
      have hle : p ≤ k := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk',hz⟩ : k ∈ s)
      apply range_mono F (b := k) (by omega) q
      obtain ⟨K,_,ek⟩ := h k q
      exact ⟨K (restrictBlock c k),ek _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mp hp).1] at hc
    have hmem : F.f p q (L (restrictBlock c p)) ∈ (F.f (p+1) q).range := by
      have eq : F.f p q (L (restrictBlock c p)) = blockSum T p q (restrictBlock c p) := e _
      rw [eq,eq_neg_of_add_eq_zero_left hc]
      exact AddSubgroup.neg_mem _ hr
    obtain ⟨y,hy⟩ := hmem
    apply hne
    apply bj.1
    rw [map_zero]
    apply (ij _).2
    exact ⟨y,injective_at (layer_onto h) F p q (by rw [F.compat,hy])⟩
  funext a
  have he : restrictBlock c (weight (powers a)) = 0 := by
    by_contra hn
    exact empty ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),hn⟩⟩
  exact congrFun he ⟨a,rfl⟩

theorem free_basis (h : Leading T A) (hl : AHSS.CoLimit A) (q : ℤ) :
    Function.Bijective (evaluate T q) :=
  ⟨eval_injective h hl q,eval_surjective h hl q⟩


variable {m : Exp r} {W : Stage m} {U : Term M E W}

def enlarge (h : n ≤ m) (a : Box n) : Box m :=
  fun i => ⟨a i, Nat.lt_of_lt_of_le (a i).isLt (Nat.succ_le_succ (h i))⟩

def truncate (h : n ≤ m) {q : ℤ} (c : Coeff M E m q) : Coeff M E n q :=
  fun a => c (enlarge h a)

lemma enlarge_injective (h : n ≤ m) : Function.Injective (enlarge h) := by
  intro a b e
  funext i
  exact Fin.ext (congrArg (@Fin.val (m i + 1)) (congrFun e i))

lemma truncate_surjective (h : n ≤ m) (q : ℤ) :
    Function.Surjective (truncate (M := M) (E := E) (q := q) h) := by
  intro c
  let d : Coeff M E m q := fun b =>
    if e : powers b ≤ n then c (fun i => ⟨b i,Nat.lt_succ_of_le (e i)⟩) else 0
  refine ⟨d,?_⟩
  funext a
  have e : powers (enlarge h a) ≤ n := fun i => Nat.le_of_lt_succ (a i).isLt
  unfold truncate d
  rw [dite_eq_left e]
  rfl

abbrev restriction (E : Theory.{0}) (Y : Stage n) (W : Stage m)
    (f : C(Y.X.X,W.X.X)) (q : ℤ) :=
  E.pull q (X := obj Y) (Y := obj W)
    (TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of W.X.X) f)

theorem restriction_formula {R : RingData E M.zeroCW} {x : ComplexOrientation M E R.one}
    (ht : Polynomial R x T) {h : n ≤ m} (hu : Truncation h T U) :
    ∃ f : C(Y.X.X,W.X.X),
      (∀ z i, W.chart (f z) i = JointTopology.Bundles.Projective.inclusion (h i) (Y.chart z i)) ∧
      ∀ q, Function.Surjective (restriction E Y W f q) ∧
      ∀ c, restriction E Y W f q (evaluate U q c) = evaluate T q (truncate h c) := by
  obtain ⟨f,hf,he⟩ := hu
  refine ⟨f,hf,?_⟩
  intro q
  have eq (c : Coeff M E m q) :
      restriction E Y W f q (evaluate U q c) = evaluate T q (truncate h c) := by
    unfold evaluate
    rw [map_sum]
    symm
    apply Fintype.sum_of_injective (enlarge h) (enlarge_injective h)
    · intro b hb
      have hn : ¬ powers b ≤ n := fun e =>
        hb ⟨fun i => ⟨b i,Nat.lt_succ_of_le (e i)⟩,rfl⟩
      change E.pull _ _ _ = _
      rw [he, ht.2.2.1 _ hn]
      rfl
    · intro a
      exact (he _ _ _ _ _).symm
  refine ⟨?_,eq⟩
  intro z
  obtain ⟨c,rfl⟩ := (ht.2.2.2.2 q).2 z
  obtain ⟨d,rfl⟩ := truncate_surjective h q c
  exact ⟨evaluate U q d,eq d⟩

open JointGeometry.Spectra.Specs SpaceBridge

def inclusionMap (Y : Stage n) (W : Stage m) (h : n ≤ m) : C(Y.X.X,W.X.X) :=
  ⟨fun z => W.chart.symm (fun i => ComplexProjective.inc (h i) (Y.chart z i)),
   W.chart.symm.continuous.comp (continuous_pi fun i =>
     (ComplexProjective.inc (h i)).continuous.comp ((continuous_apply i).comp Y.chart.continuous))⟩

lemma inclusion_chart (h : n ≤ m) (z : Y.X.X) (i : Fin r) :
    W.chart (inclusionMap Y W h z) i = JointTopology.Bundles.Projective.inclusion (h i) (Y.chart z i) :=
  congrFun (W.chart.apply_symm_apply _) i

abbrev inclPlus (Y : Stage n) (W : Stage m) (h : n ≤ m) :=
  TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of W.X.X) (inclusionMap Y W h)

def axisMap (M : ProjectiveModel) (Y : Stage n) (i : Fin r) :
    BasedMap (obj Y).val (infiniteCW M).val :=
  ⟨⟨Sum.elim (fun z => ComplexProjectiveSpec.stage (n i) (Y.chart z i))
      (fun _ => (infiniteCW M).val.point),
    ((ComplexProjectiveSpec.stage (n i)).continuous.comp
      ((continuous_apply i).comp Y.chart.continuous)).sumElim continuous_const⟩,rfl⟩

lemma axis_comp (M : ProjectiveModel) (h : n ≤ m) (i : Fin r) :
    (axisMap M W i).comp (inclPlus Y W h) = axisMap M Y i := by
  ext z
  cases z with
  | inl z =>
    change ComplexProjectiveSpec.stage (m i) (W.chart (inclusionMap Y W h z) i) = _
    rw [inclusion_chart]
    rfl
  | inr z => rfl

abbrev lifted (Y : Stage n) (x : E.H 2 (infiniteCW M)) (i : Fin r) :=
  E.pull 2 (X := obj Y) (Y := infiniteCW M) (axisMap M Y i) x

lemma lifted_natural (h : n ≤ m) (x : E.H 2 (infiniteCW M)) (i : Fin r) :
    restriction E Y W (inclusionMap Y W h) 2 (lifted (M := M) W x i) =
      lifted (M := M) Y x i := by
  exact DFunLike.congr_fun ((E.composition 2 (X := obj Y) (Y := obj W) (Z := infiniteCW M)
    (inclPlus Y W h) (axisMap M W i)).symm.trans (by rw [axis_comp])) x

abbrev terminal (Y : Stage n) :=
  TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of (PUnit : Type))
    (ContinuousMap.const _ PUnit.unit)

def wordTerm (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n) :
    ∀ (l : List (Fin r)) (q t : ℤ), q = t + 2*l.length →
      E.H t (pointCW M) →+ E.H q (obj Y)
  | [], q, t, d => by
    have e : q = t := by simpa using d
    clear d
    subst q
    exact E.pull t (X := obj Y) (Y := pointCW M) (terminal Y)
  | i :: l, q, t, d =>
    (R.prod (smashDiagonal (obj Y)) (show q = 2 + (t + 2*l.length) by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at d; omega)
      (lifted (M := M) Y x i)).comp (wordTerm R x Y l _ t rfl)

lemma word_natural (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (h : n ≤ m)
    (l : List (Fin r)) (q t : ℤ) (d : q = t + 2*l.length) (c : E.H t (pointCW M)) :
    restriction E Y W (inclusionMap Y W h) q (wordTerm R x W l q t d c) =
      wordTerm R x Y l q t d c := by
  induction l generalizing q with
  | nil =>
    have e : q = t := by simpa using d
    subst e
    simp only [wordTerm]
    have hc : (terminal W).comp (inclPlus Y W h) = terminal Y := by
      ext z
      cases z <;> rfl
    exact DFunLike.congr_fun ((E.composition q (X := obj Y) (Y := obj W) (Z := pointCW M)
      (inclPlus Y W h) (terminal W)).symm.trans (by rw [hc])) c
  | cons i l ih =>
    have w : q = 2 + (t + 2*l.length) := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at d
      omega
    have eq := R.natural (smashDiagonal (obj Y)) (smashDiagonal (obj W))
      (inclPlus Y W h) (inclPlus Y W h) (inclPlus Y W h)
      (fun z a b e => smashCongr (inclPlus Y W h) (inclPlus Y W h) (x := z) (y := z) e)
      w (lifted (M := M) W x i) (wordTerm R x W l _ t rfl c)
    simp only [wordTerm,AddMonoidHom.comp_apply]
    refine eq.trans ?_
    exact congrArg₂ (fun a b => R.prod (smashDiagonal (obj Y)) w a b)
      (lifted_natural (M := M) h x i) (ih _ rfl)

def word (a : Exp r) : List (Fin r) :=
  (List.ofFn fun i => List.replicate (a i) i).flatten

lemma word_weight (a : Exp r) : weight a = 2 * (word a).length := by
  simp [word,weight,List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]

def monomials (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n) :
    Term M E Y :=
  fun a q t d => wordTerm R x Y (word a) q t (by rw [← word_weight]; exact d)

theorem monomial_truncation (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (h : n ≤ m) :
    Truncation h (monomials R x Y) (monomials R x W) :=
  ⟨inclusionMap Y W h,inclusion_chart h,fun a q t _ c => word_natural R x h (word a) q t _ c⟩


lemma word_zero : word (0 : Exp r) = [] := by
  have e := word_weight (0 : Exp r)
  simp [weight] at e
  simpa using e

lemma word_variable (i : Fin r) : word (variableExp i) = [i] := by
  have e := word_weight (variableExp i)
  have hw : weight (variableExp i) = 2 := by simp [weight,variableExp,Pi.single_apply]
  have mem : i ∈ word (variableExp i) := by
    apply List.mem_flatten.mpr
    refine ⟨List.replicate (variableExp i i) i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    simp [variableExp]
  cases h : word (variableExp i) with
  | nil => simp [h] at mem
  | cons j l =>
    rw [h,List.length_cons] at e
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [h] at mem
    rw [mem]

lemma pull_unit (R : RingData E M.zeroCW) (z : E.H 2 (obj Y)) :
    R.prod (smashDiagonal (obj Y)) (show (2 : ℤ) = 2 + 0 by decide) z
      (E.pull 0 (X := obj Y) (Y := pointCW M) (terminal Y) R.one) = z := by
  have he : ∀ u a b, smashDiagonal (obj Y) u = smashPoint _ _ a b →
      unitRight (obj Y) u = smashPoint _ _ a (terminal Y b) := by
    intro u a b e
    refine Eq.trans ?_ (smashCongr (BasedMap.id (obj Y).val) (terminal Y) (x := u) (y := u) e)
    cases u with
    | inl u => rfl
    | inr u =>
      cases u
      exact (unitRight (obj Y)).point_eq
  have hh := R.natural (smashDiagonal (obj Y)) (unitRight (obj Y))
    (.id _) (terminal Y) (.id _) he (show (2 : ℤ) = 2+0 by decide) z R.one
  rw [E.identity,R.rightUnit (unitRight (obj Y)) (fun _ => rfl)] at hh
  exact hh.symm

lemma monomial_zero (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M))
    (q : ℤ) (c : E.H q (pointCW M)) :
    monomials R x Y 0 q q (by simp [weight]) c =
      E.pull q (X := obj Y) (Y := pointCW M) (terminal Y) c := by
  unfold monomials
  generalize_proofs h
  revert h
  rw [word_zero]
  intro h
  simp [wordTerm]

lemma monomial_variable (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (i : Fin r) :
    monomials R x Y (variableExp i) 2 0 (by simp [weight,variableExp,Pi.single_apply]) R.one =
      lifted (M := M) Y x i := by
  unfold monomials
  generalize_proofs h
  revert h
  rw [word_variable]
  intro h
  simp only [wordTerm,AddMonoidHom.comp_apply]
  exact pull_unit R _


/-- Collect the degrees while rearranging homogeneous products. -/
abbrev Homogeneous (E : Theory.{0}) (V : CW.{0}) := Σ q : ℤ, ↥(E.H q V)

section
variable {V : CW.{0}} {hp : IsObject pt.{0}} (R : RingData E hp)

def cup (a b : Homogeneous E V) : Homogeneous E V :=
  ⟨a.1+b.1,R.prod (smashDiagonal V) rfl a.2 b.2⟩

lemma cup_mk {p q k : ℤ} (h : k = p+q) (a : E.H p V) (b : E.H q V) :
    cup R (V := V) ⟨p,a⟩ ⟨q,b⟩ = ⟨k,R.prod (smashDiagonal V) h a b⟩ := by
  subst k
  rfl

lemma cup_assoc (a b c : Homogeneous E V) :
    cup R (cup R a b) c = cup R a (cup R b c) := by
  obtain ⟨p,a⟩ := a
  obtain ⟨q,b⟩ := b
  obtain ⟨k,c⟩ := c
  have h := R.assoc (smashDiagonal V) (smashDiagonal V) (smashDiagonal V) (smashDiagonal V)
    (fun z => .inl ⟨z,z,z,z,z,rfl,rfl,rfl,rfl⟩) rfl a b c
  change Sigma.mk (β := fun q => ↥(E.H q V)) (p+q+k) (R.prod (smashDiagonal V) rfl
    (R.prod (smashDiagonal V) rfl a b) c) = _
  rw [h]
  exact (cup_mk R (V := V) (add_assoc p q k) a (R.prod (smashDiagonal V) rfl b c)).symm

def actWord (g : Fin r → E.H 2 V) : List (Fin r) → Homogeneous E V → Homogeneous E V
  | [], z => z
  | i::l, z => cup R ⟨2,g i⟩ (actWord g l z)

lemma actWord_append (g : Fin r → E.H 2 V) (l k : List (Fin r)) (z : Homogeneous E V) :
    actWord R g (l ++ k) z = actWord R g l (actWord R g k z) := by
  induction l <;> simp_all [actWord]

lemma actWord_left (g : Fin r → E.H 2 V) (l : List (Fin r)) (a b : Homogeneous E V) :
    cup R (actWord R g l a) b = actWord R g l (cup R a b) := by
  induction l <;> simp_all [actWord,cup_assoc]

end

section
variable {V : CW.{0}} {R : RingData E M.zeroCW} (hc : CommutativeProducts (M := M) R)
include hc

lemma swap_even (a : Homogeneous E V) (b : E.H 2 V) :
    cup R a ⟨2,b⟩ = cup R ⟨2,b⟩ a := by
  obtain ⟨p,a⟩ := a
  have h := hc V (smashDiagonal V) (fun _ => rfl) p 2 a b
  rw [PageProducts.sign, ite_eq_left (by omega)] at h
  exact (congrArg (Sigma.mk (β := fun q => ↥(E.H q V)) (p+2)) h).trans
    (cup_mk R (V := V) (add_comm p 2) b a).symm

lemma actWord_right (g : Fin r → E.H 2 V) (l : List (Fin r)) (a b : Homogeneous E V) :
    cup R a (actWord R g l b) = actWord R g l (cup R a b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [actWord]
    rw [← cup_assoc,swap_even hc,cup_assoc,ih]

lemma actWord_perm (g : Fin r → E.H 2 V) {l k : List (Fin r)} (h : l.Perm k)
    (z : Homogeneous E V) : actWord R g l z = actWord R g k z := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [actWord,ih]
  | swap i j l =>
    simp only [actWord]
    rw [← cup_assoc,swap_even hc,cup_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end

lemma count_word (a : Exp r) (i : Fin r) : (word a).count i = a i := by
  simp [word,List.count_flatten,List.map_ofFn,Function.comp_def,List.count_replicate,List.sum_ofFn]

lemma word_add (a b : Exp r) : (word a ++ word b).Perm (word (a+b)) :=
  List.perm_iff_count.mpr fun i => by simp [count_word]

abbrev generators (Y : Stage n) (x : E.H 2 (infiniteCW M)) : Fin r → E.H 2 (obj Y) :=
  lifted (M := M) Y x

lemma word_action (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (l : List (Fin r))
    (q t : ℤ) (h : q = t + 2*l.length) (c : E.H t (pointCW M)) :
    (⟨q,wordTerm R x Y l q t h c⟩ : Homogeneous E (obj Y)) =
    actWord R (generators (M := M) Y x) l
      ⟨t,E.pull t (X := obj Y) (Y := pointCW M) (terminal Y) c⟩ := by
  induction l generalizing q with
  | nil =>
    have e : q = t := by simpa using h
    subst e
    simp [wordTerm,actWord]
  | cons i l ih =>
    rw [actWord,← ih _ rfl]
    simp only [wordTerm,AddMonoidHom.comp_apply]
    exact (cup_mk R (V := obj Y) _ _ _).symm


lemma constant_product (R : RingData E M.zeroCW) (Y : Stage n) {t v : ℤ}
    (c : E.H t (pointCW M)) (e : E.H v (pointCW M)) :
    cup R (V := obj Y)
      ⟨t,E.pull t (X := obj Y) (Y := pointCW M) (terminal Y) c⟩
      ⟨v,E.pull v (X := obj Y) (Y := pointCW M) (terminal Y) e⟩ =
      ⟨t+v,E.pull (t+v) (X := obj Y) (Y := pointCW M) (terminal Y)
        (R.prod (smashDiagonal (pointCW M)) rfl c e)⟩ := by
  have h := R.natural (smashDiagonal (obj Y)) (smashDiagonal (pointCW M))
    (terminal Y) (terminal Y) (terminal Y)
    (fun z _ _ hz => smashCongr (terminal Y) (terminal Y) (x := z) (y := z) hz)
    rfl c e
  exact congrArg (Sigma.mk (β := fun q => ↥(E.H q (obj Y))) (t+v)) h.symm

theorem monomial_product {R : RingData E M.zeroCW} (hc : CommutativeProducts (M := M) R)
    (x : E.H 2 (infiniteCW M)) (Y : Stage n) (a d : Exp r) (q t u v : ℤ)
    (h : q = t + weight a) (k : u = v + weight d)
    (c : E.H t (pointCW M)) (e : E.H v (pointCW M)) :
    R.prod (smashDiagonal (obj Y)) rfl (monomials R x Y a q t h c)
        (monomials R x Y d u v k e) =
      monomials R x Y (a+d) (q+u) (t+v) (by
        simp only [weight, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] at *
        omega) (R.prod (smashDiagonal (pointCW M)) rfl c e) := by
  suffices eq : cup R (V := obj Y) ⟨q,monomials R x Y a q t h c⟩
      ⟨u,monomials R x Y d u v k e⟩ =
      ⟨q+u,monomials R x Y (a+d) (q+u) (t+v) (by
        simp only [weight, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] at *
        omega) (R.prod (smashDiagonal (pointCW M)) rfl c e)⟩ from
    eq_of_heq (Sigma.mk.inj eq).2
  unfold monomials
  rw [word_action,word_action,word_action,actWord_left,actWord_right hc,
      constant_product,← actWord_append,actWord_perm hc _ (word_add a d)]


open JointTopology.Bundles Projective Grass Schubert P202.Cellular

lemma flag_one : flag ℂ 1 = Submodule.span ℂ {Projective.pad (n := 1) ![1,0]} := by
  apply le_antisymm
  · intro v hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v 0,?_⟩
    funext i
    match i with
    | 0 => simp [Projective.pad]
    | 1 => simp [Projective.pad,hv 1 le_rfl]
    | j+2 => simp [Projective.pad,hv (j+2) (by omega)]
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    intro i hi
    match i with
    | 0 => omega
    | 1 => simp [Projective.pad]
    | j+2 => simp [Projective.pad]

lemma bottom_line (M : ProjectiveModel) (w : LineSpaces.Infinite ℂ)
    (h : Module.finrank ℂ ↥(w.space ⊓ flag ℂ 1) = 1) :
    w = (infiniteCW M).val.point := by
  let b : LineSpaces.Infinite ℂ := (infiniteCW M).val.point
  have he : b.space = flag ℂ 1 := M.infinity.trans flag_one.symm
  letI := plane_finite w
  letI := plane_finite b
  rw [← he] at h
  have eq : w.space = b.space :=
    (Submodule.eq_of_le_of_finrank_eq (inf_le_left : w.space ⊓ b.space ≤ w.space)
      (h.trans (plane_rank w).symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (h.trans (plane_rank b).symm))
  change w = b
  generalize b = b' at eq ⊢
  cases w
  cases b'
  congr

open PageProducts.ProductCW (Label Rect)

structure CellIndex (n : Exp r) (X : FinCW.{0}) where
  cells : Box n ≃ Label X
  degree : ∀ a, ((cells a).1 : ℤ) = weight (powers a)

def CellIndex.layer {X : FinCW.{0}} (I : CellIndex n X) (p : ℕ) :
    Cell X.X p ≃ Layer n p where
  toFun c := ⟨I.cells.symm ⟨p,c⟩,by rw [← I.degree,I.cells.apply_symm_apply]⟩
  invFun a := by
    have h : (I.cells a.val).1 = p := by exact_mod_cast (I.degree a.val).trans a.property
    exact h ▸ (I.cells a.val).2
  left_inv c := by
    dsimp
    generalize_proofs h
    have e := I.cells.apply_symm_apply (⟨p,c⟩ : Label X)
    exact eq_of_heq ((eqRec_heq _ _).trans (Sigma.mk.inj (show
      Sigma.mk (β := Cell X.X) _ (I.cells (I.cells.symm ⟨p,c⟩)).2 = ⟨p,c⟩ from e)).2)
  right_inv a := by
    apply Subtype.ext
    apply I.cells.injective
    dsimp
    rw [I.cells.apply_symm_apply]
    exact Sigma.ext (by exact_mod_cast ((I.degree a.val).trans a.property).symm) (eqRec_heq _ _)

open ProjectiveCellCharts (Pivot region Rectangles)

def stratum {X : FinCW.{0}} (c : Label X) := openCell X.X c.1 c.2

def Classified {X : FinCW.{0}} (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X) : Prop :=
  ∀ a z, z ∈ stratum (X := X) (I.cells a) ↔
    ∀ i, Pivot (ComplexProjectiveSpec.stage (n i) (e z i)) (a i)

structure Factor (d : ℕ) where
  X : FinCW.{0}
  e : X.X ≃ₜ Lines ℂ d
  top : ∀ z, z ∈ sk X (2*d)
  bottom : ∀ (M : ProjectiveModel) (z : X.X), z ∈ sk X 1 →
    ComplexProjectiveSpec.stage d (e z) = (infiniteCW M).val.point

  cells : Fin (d+1) ≃ Label X
  degree : ∀ i, (cells i).1 = 2*i.val
  classification : ∀ i z, z ∈ stratum (X := X) (cells i) ↔
    Pivot (ComplexProjectiveSpec.stage d (e z)) i.val

lemma factor_exists (d : ℕ) : Nonempty (Factor d) := by
  obtain ⟨S,hS⟩ := LineSpaces.complexCells
  letI := S.cw
  obtain ⟨B,_,hb,hemb,C,e,he⟩ := S.stages (d+1)
  letI := C
  have dim_eq (k : ℕ) (c : Cell (Lines ℂ d) k) :
      2 * S.label ⟨k,(e k c).val⟩ 0 = k := by
    simpa [Schubert.dim,Complex.finrank_real_complex] using S.dimension k (e k c).val
  have bound (k : ℕ) (c : Cell (Lines ℂ d) k) : k ≤ 2*d := by
    have := (hb k _ |>.mp (e k c).property) 0
    have := dim_eq k c
    omega
  have fin : Finite (Σ k, Cell (Lines ℂ d) k) := by
    let f : (Σ k, Cell (Lines ℂ d) k) → Fin (2*d+1) :=
      fun a => ⟨a.1,Nat.lt_succ_of_le (bound a.1 a.2)⟩
    apply Finite.of_injective f
    rintro ⟨k,c⟩ ⟨l,b⟩ h
    have eq : k = l := congrArg Fin.val h
    subst l
    have hd := dim_eq k c
    obtain ⟨j,hj⟩ : ∃ j, k = 2*j := ⟨_,hd.symm⟩
    subst k
    letI := (hS j).1.some
    have ec : c = b := (e _).injective (Subtype.ext (Subsingleton.elim _ _))
    rw [ec]
  let F : FinCW.{0} := ⟨Lines ℂ d,fin⟩
  have cell (i : Fin (d+1)) : Nonempty (Cell F.X (2*i.val)) := by
    letI := (hS i.val).1.some
    let u : Cell (LineSpaces.Infinite ℂ) (2*i.val) := default
    have hd : 2*S.label ⟨_,u⟩ 0 = 2*i.val := by
      simpa [Schubert.dim,Complex.finrank_real_complex] using S.dimension _ u
    refine ⟨(e _).symm ⟨u,(hb _ _).mpr ?_⟩⟩
    intro j
    fin_cases j
    change S.label ⟨_,u⟩ 0 < d+1
    omega
  let idx : Fin (d+1) → Label F := fun i => ⟨2*i.val,(cell i).some⟩
  have bij : Function.Bijective idx := by
    constructor
    · intro i j h
      have hh : 2*i.val = 2*j.val := congrArg Sigma.fst h
      exact Fin.ext (by omega)
    · rintro ⟨k,c⟩
      obtain ⟨j,hj⟩ : ∃ j, k = 2*j := ⟨_,(dim_eq k c).symm⟩
      subst k
      have := bound _ c
      let i : Fin (d+1) := ⟨j,by omega⟩
      letI := (hS j).1.some
      have eq : (cell i).some = c := (e _).injective (Subtype.ext (Subsingleton.elim _ _))
      exact ⟨i,congrArg (Sigma.mk (β := Cell F.X) (2*j)) eq⟩
  refine ⟨F,Homeomorph.refl _,?_,?_,Equiv.ofBijective idx bij,fun _ => rfl,?_⟩
  · intro z
    have hz : z ∈ ⋃ k, ⋃ c, openCell F.X k c := by rw [CWStructure.cover]; trivial
    obtain ⟨k,c,hc⟩ := Set.mem_iUnion₂.mp hz
    simp only [sk,skeletonLT,Set.mem_iUnion]
    exact ⟨k,by have := bound k c; omega,c,hc⟩
  · intro M z hz
    simp only [sk,skeletonLT,Set.mem_iUnion] at hz
    obtain ⟨k,hk,c,u,rfl⟩ := hz
    have hmem : ComplexProjectiveSpec.stage d (interiorMap F.X k c u) ∈
        openCell (LineSpaces.Infinite ℂ) k (e k c).val := ⟨u,(he k c _).symm⟩
    rw [S.strata] at hmem
    apply bottom_line M
    have heq := dim_eq k c
    have hz : S.label ⟨k,(e k c).val⟩ 0 = 0 := by omega
    exact (show pivots _ _ from hmem) 1 |>.trans (by simp [Finset.filter_singleton,hz])

  · intro i z
    let c := (cell i).some
    let a := S.label ⟨_,(e _ c).val⟩
    have ha : a 0 = i.val := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (dim_eq _ c)
    change z ∈ openCell (Lines ℂ d) _ c ↔ Pivot (ComplexProjectiveSpec.stage d z) i.val
    have iffCell : z ∈ openCell (Lines ℂ d) _ c ↔
        ComplexProjectiveSpec.stage d z ∈ openCell (LineSpaces.Infinite ℂ) _ (e _ c).val := by
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨v,(he _ c _).symm⟩
      · rintro ⟨v,hv⟩
        exact ⟨v,hemb.injective ((he _ c _).trans hv)⟩
    rw [iffCell,S.strata]
    refine ⟨fun h => ⟨a,h,ha⟩,?_⟩
    rintro ⟨b,p,hb⟩
    have eq : a = b := by
      ext j
      fin_cases j
      exact ha.trans hb.symm
    exact (show pivots a _ from eq.symm ▸ p)

def consHomeo (α : Fin (r+1) → Type) [∀ i, TopologicalSpace (α i)] :
    α 0 × (∀ i : Fin r, α i.succ) ≃ₜ (∀ i, α i) where
  toEquiv := Fin.consEquiv α
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simpa [Fin.consEquiv] using
        (continuous_fst : Continuous (fun z : α 0 × (∀ i : Fin r, α i.succ) => z.1))
    | succ i => simpa [Fin.consEquiv, Function.comp_def] using
        ((continuous_apply i).comp (continuous_snd :
          Continuous (fun z : α 0 × (∀ i : Fin r, α i.succ) => z.2)))
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

lemma indexed_product (n : Exp (r+1)) (F : Factor (n 0)) {X : FinCW.{0}}
    (I : CellIndex (fun i => n i.succ) X)
    (u : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i.succ))) (hu : Classified u I) :
    ∃ (W : FinCW.{0}) (b : W.X ≃ₜ F.X.X × X.X), PageProducts.Filtered F.X X W b ∧
      ∃ J : CellIndex n W, Classified
        ((b.trans (F.e.prodCongr u)).trans (consHomeo (fun i => Lines ℂ (n i)))) J := by
  obtain ⟨@⟨A,a,b,c,d,e,f,g,h⟩,eq⟩ := PageProducts.ProductCW.existsCW F.X X
  change A = PageProducts.ProductCW.cells F.X X at eq
  subst A
  let C := @CWStructure.mk _ _ (PageProducts.ProductCW.cells F.X X) a b c d e f g h
  let W : FinCW.{0} := @FinCW.mk (F.X.X × X.X) _ C (PageProducts.ProductCW.finite F.X X)
  let rect : Label F.X × Label X ≃ Label W :=
    { toFun := fun z => ⟨z.1.1+z.2.1, (⟨z,rfl⟩ : Rect F.X X _)⟩
      invFun := PageProducts.ProductCW.forget F.X X
      left_inv := fun _ => rfl
      right_inv := fun _ => PageProducts.ProductCW.injective F.X X rfl }
  let lab := ((Fin.consEquiv (fun i => Fin (n i+1))).symm.trans
    (F.cells.prodCongr I.cells)).trans rect
  refine ⟨W,Homeomorph.refl _,PageProducts.ProductCW.stages F.X X,⟨lab,?_⟩,?_⟩
  · intro v
    change (((F.cells (v 0)).1 + (I.cells (fun i => v i.succ)).1 : ℕ) : ℤ) = _
    rw [Nat.cast_add,F.degree,I.degree]
    simp [weight,powers,Fin.sum_univ_succ,mul_add]
  · intro v z
    have hrect : z ∈ stratum (X := W) (lab v) ↔
        z.1 ∈ stratum (X := F.X) (F.cells (v 0)) ∧
        z.2 ∈ stratum (X := X) (I.cells (fun j => v j.succ)) :=
      Set.ext_iff.mp (PageProducts.ProductCW.rectangle F.X X _ (lab v).2) z
    rw [hrect,F.classification,hu]
    change _ ↔ ∀ i, Pivot (ComplexProjectiveSpec.stage (n i)
      (Fin.cons (α := fun j => Lines ℂ (n j)) (F.e z.1) (u z.2) i)) (v i)
    constructor
    · rintro ⟨hz,hz'⟩ i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact hz
      | succ i => rw [Fin.cons_succ]; exact hz' i
    · intro h
      exact ⟨by simpa only [Fin.cons_zero] using h 0,
        fun i => by simpa only [Fin.cons_succ] using h i.succ⟩

lemma finite_model (n : Exp r) (hr : 1 ≤ r) :
    ∃ (X : FinCW.{0}) (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))),
      (∃ I : CellIndex n X, Classified e I) ∧ ∀ (M : ProjectiveModel) (z : X.X), z ∈ sk X 1 → ∀ i,
        ComplexProjectiveSpec.stage (n i) (e z i) = (infiniteCW M).val.point := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨F⟩ := factor_exists (n 0)
    by_cases e : r = 0
    · subst r
      letI : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
      refine ⟨F.X,F.e.trans (Homeomorph.piUnique (fun i => Lines ℂ (n i))).symm,?_,?_⟩
      · refine ⟨⟨(Equiv.piUnique (fun i => Fin (n i+1))).trans F.cells,?_⟩,?_⟩
        · intro u
          change ((F.cells (u 0)).1 : ℤ) = _
          rw [F.degree]
          simp [weight,powers,Fin.sum_univ_succ]
        · intro a z
          exact ⟨fun h i => by
            have ei : i = default := Subsingleton.elim _ _
            subst i
            exact (F.classification _ _).mp h,
            fun h => (F.classification _ _).mpr (h default)⟩
      intro M z hz i
      have hi : i = default := Subsingleton.elim _ _
      subst i
      have eq := (Homeomorph.piUnique (fun i => Lines ℂ (n i))).apply_symm_apply (F.e z)
      exact (congrArg (ComplexProjectiveSpec.stage _) eq).trans (F.bottom M z hz)
    obtain ⟨X,a,⟨I,hI⟩,ha⟩ := ih (fun i => n i.succ) (by omega)
    obtain ⟨W,b,hb,hw⟩ := indexed_product n F I a hI
    refine ⟨W,(b.trans (F.e.prodCongr a)).trans (consHomeo (fun i => Lines ℂ (n i))),hw,?_⟩
    intro M z hz i
    obtain ⟨u,v,huv,hu,hv⟩ := (hb z 1).mp hz
    have un : 0 ≤ u := le_of_not_gt fun h => AHSS.emptySk F.X h hu
    have vn : 0 ≤ v := le_of_not_gt fun h => AHSS.emptySk X h hv
    change ComplexProjectiveSpec.stage (n i)
      (Fin.cons (α := fun j => Lines ℂ (n j)) (F.e (b z).1) (a (b z).2) i) = _
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact F.bottom M _ (P202.Topology.skeletonLT_mono (by omega) hu)
    | succ i =>
      rw [Fin.cons_succ]
      exact ha M _ (P202.Topology.skeletonLT_mono (by omega) hv) i

lemma lift_of_zero {p q : ℤ} (hl : AHSS.CoLimit A) (z : E.H q (obj Y))
    (hz : E.pull q (X := ⟨_,Y.G.sub p⟩) (Y := obj Y) (IncidenceSpec.incl Y.X p) z = 0) :
    ∃ y, forgetRel A p q y = z := by
  obtain ⟨F,hF,ker,_⟩ := hl
  have h : z ∈ (F p q).range := by rw [ker]; exact hz
  obtain ⟨y,hy⟩ := h
  exact ⟨y,(hF p q y).symm.trans hy⟩

lemma lift_zero_column (hl : AHSS.CoLimit A) {q : ℤ} (z : E.H q (obj Y)) :
    ∃ y, forgetRel A 0 q y = z := by
  apply lift_of_zero hl
  have h : IncidenceSpec.incl Y.X 0 = BasedMap.const _ _ := by
    ext t
    cases t with
    | inl a => exact (AHSS.emptySk Y.X (by decide : (0:ℤ)-1 < 0) a.property).elim
    | inr => rfl
  rw [h]
  exact Incidence.pullZero E q _ _ z

lemma lift_variable (hl : AHSS.CoLimit A) (x : E.H 2 (infiniteCW M)) (i : Fin r)
    (hb : ∀ z : Y.X.X, z ∈ sk Y.X 1 → ComplexProjectiveSpec.stage (n i) (Y.chart z i) =
        (infiniteCW M).val.point) :
    ∃ y, forgetRel A 2 2 y = lifted (M := M) Y x i := by
  apply lift_of_zero hl
  have h : (axisMap M Y i).comp (IncidenceSpec.incl Y.X 2) = BasedMap.const _ _ := by
    ext t
    cases t with
    | inl a => exact hb a.val a.property
    | inr => rfl
  have eq := E.composition 2 (X := ⟨_,Y.G.sub 2⟩) (Y := obj Y) (Z := infiniteCW M)
    (IncidenceSpec.incl Y.X 2) (axisMap M Y i)
  rw [h] at eq
  exact (DFunLike.congr_fun eq.symm x).trans (Incidence.pullZero E 2 _ _ x)

lemma lift_word {R : RingData E M.zeroCW} (hl : AHSS.CoLimit A)
    {μ : PageProducts.Pairing A.C A.C A.C} (hm : Limit R A μ)
    (x : E.H 2 (infiniteCW M)) (i : Fin r)
    (hi : ∃ y, forgetRel A 2 2 y = lifted (M := M) Y x i)
    (b : ℕ) (q t : ℤ) (h : q = t + 2*(List.replicate b i).length)
    (c : E.H t (pointCW M)) :
    ∃ y, forgetRel A (2*b) q y = wordTerm R x Y (List.replicate b i) q t h c := by
  obtain ⟨f,hf,prod⟩ := hm
  have ef : f = smashDiagonal (obj Y) := BasedMap.ext hf
  subst f
  induction b generalizing q with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    exact lift_zero_column hl _
  | succ b ih =>
    obtain ⟨a,ha⟩ := hi
    obtain ⟨z,hz⟩ := ih _ rfl
    have hq : q = 2 + (t+2*(List.replicate b i).length) := by
      simp only [List.length_replicate,Nat.cast_succ] at h ⊢
      omega
    obtain ⟨w,hw,_⟩ := prod (show 2*((b+1 : ℕ) : ℤ) = 2+2*b by omega) hq a z
    refine ⟨w,?_⟩
    rw [hw,ha,hz]
    simp only [List.replicate_succ,wordTerm,AddMonoidHom.comp_apply]


lemma power_zero_model (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (d : ℕ) :
    ∃ W : Stage (fun _ : Fin 1 => d),
      ∀ b : ℕ, d < b → ∀ q t h, wordTerm R x W (List.replicate b 0) q t h = 0 := by
  obtain ⟨F⟩ := factor_exists d
  obtain ⟨D,B,_,_,_,_,_,_,all⟩ := productsAHSS.2 E M.zeroCW R
  obtain ⟨_,_,hl,_,⟨δ⟩,μ,hm,_⟩ := all F.X
  let W : Stage (fun _ : Fin 1 => d) :=
    ⟨F.X,F.e.trans (Homeomorph.piUnique (fun _ : Fin 1 => Lines ℂ d)).symm,D F.X⟩
  have hb (z : W.X.X) (hz : z ∈ sk W.X 1) :
      ComplexProjectiveSpec.stage d (W.chart z 0) = (infiniteCW M).val.point := by
    have eq : W.chart z 0 = F.e z :=
      (Homeomorph.piUnique (fun _ : Fin 1 => Lines ℂ d)).apply_symm_apply (F.e z)
    rw [eq]
    exact F.bottom M z hz
  have hi := lift_variable (Y := W) (M := M) (A := B F.X) hl x 0 hb
  refine ⟨W,?_⟩
  intro b hdb q t h
  ext c
  obtain ⟨y,hy⟩ := lift_word (Y := W) (M := M) (A := B F.X) hl
    (hm δ).2.2.2.2 x 0 hi b q t h c
  have htop : Set.univ ⊆ sk F.X (2*(b:ℤ)-1) :=
    fun z _ => P202.Topology.skeletonLT_mono (by omega : (2*(d:ℤ)+1).toNat ≤ (2*(b:ℤ)-1+1).toNat) (F.top z)
  have hs := E.reduced q ((D F.X).Q (2*b)).obj (AHSS.collapsed _ htop)
  rw [← hy]
  unfold forgetRel
  exact (congrArg (E.pull q (X := obj W) (Y := (W.G.Q (2*b)).obj) (AHSS.projection W.G (2*b)))
    (hs.elim ((B F.X).a (2*b) q y) 0)).trans (map_zero _)

def factorProjection (Y : Stage n) (i : Fin r) (W : Stage (fun _ : Fin 1 => n i)) :
    C(Y.X.X,W.X.X) :=
  ⟨fun z => W.chart.symm (fun _ => Y.chart z i),
    W.chart.symm.continuous.comp (continuous_pi fun _ =>
      (continuous_apply i).comp Y.chart.continuous)⟩

lemma replicate_step (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n)
    (i : Fin r) (b : ℕ) (q t : ℤ) (h : q = t + 2*(List.replicate (b+1) i).length)
    (c : E.H t (pointCW M)) :
    wordTerm R x Y (List.replicate (b+1) i) q t h c =
      R.prod (smashDiagonal (obj Y)) (show q = 2 + (t+2*b) by
        simp only [List.length_replicate,Nat.cast_succ] at h; omega)
        (lifted (M := M) Y x i) (wordTerm R x Y (List.replicate b i) (t+2*b) t (by simp) c) := by
  have aux (u : ℤ) (e : u = t + 2*(List.replicate b i).length) (w : q = 2+u) :
      wordTerm R x Y (List.replicate (b+1) i) q t h c =
        R.prod (smashDiagonal (obj Y)) w (lifted (M := M) Y x i)
          (wordTerm R x Y (List.replicate b i) u t e c) := by
    subst u
    simp only [List.replicate_succ,wordTerm,AddMonoidHom.comp_apply]
  exact aux _ _ _

lemma power_pull (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n)
    (i : Fin r) (W : Stage (fun _ : Fin 1 => n i)) (b : ℕ) (q t : ℤ)
    (h : q = t + 2*(List.replicate b (0 : Fin 1)).length)
    (k : q = t + 2*(List.replicate b i).length) (c : E.H t (pointCW M)) :
    E.pull q (X := obj Y) (Y := obj W)
      (TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of W.X.X) (factorProjection Y i W))
      (wordTerm R x W (List.replicate b 0) q t h c) =
      wordTerm R x Y (List.replicate b i) q t k c := by
  let f : BasedMap (obj Y).val (obj W).val :=
    TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of W.X.X) (factorProjection Y i W)
  have hx : (axisMap M W 0).comp f = axisMap M Y i := by
    ext z
    cases z with
    | inl z =>
      change ComplexProjectiveSpec.stage (n i) (W.chart (W.chart.symm (fun _ => Y.chart z i)) 0) = _
      rw [W.chart.apply_symm_apply]
      rfl
    | inr => rfl
  have hvar : E.pull 2 (X := obj Y) (Y := obj W) f (lifted (M := M) W x 0) =
      lifted (M := M) Y x i :=
    DFunLike.congr_fun ((E.composition 2 (X := obj Y) (Y := obj W) (Z := infiniteCW M)
      f (axisMap M W 0)).symm.trans (by rw [hx])) x
  induction b generalizing q with
  | zero =>
    have e : q = t := by simpa using h
    subst e
    have he : (terminal W).comp f = terminal Y := by ext z; cases z <;> rfl
    simp only [List.replicate_zero,wordTerm]
    exact DFunLike.congr_fun ((E.composition q (X := obj Y) (Y := obj W) (Z := pointCW M)
      f (terminal W)).symm.trans (by rw [he])) c
  | succ b ih =>
    have w : q = 2 + (t + 2*b) := by
      simp only [List.length_replicate,Nat.cast_succ] at h
      omega
    have eq := R.natural (smashDiagonal (obj Y)) (smashDiagonal (obj W)) f f f
      (fun z a b e => smashCongr f f (x := z) (y := z) e) w (lifted (M := M) W x 0)
      (wordTerm R x W (List.replicate b 0) (t+2*b) t (by simp) c)
    rw [hvar,show E.pull _ (X := obj Y) (Y := obj W) f _ = _ from ih (t+2*b) (by simp) (by simp)] at eq
    rw [replicate_step R x W 0 b q t h c,replicate_step R x Y i b q t k c]
    exact eq

lemma power_zero (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n)
    (i : Fin r) (b : ℕ) (hb : n i < b) (q t : ℤ) (k : q = t + 2*(List.replicate b i).length)
    (c : E.H t (pointCW M)) : wordTerm R x Y (List.replicate b i) q t k c = 0 := by
  obtain ⟨W,hW⟩ := power_zero_model R x (n i)
  rw [← power_pull R x Y i W b q t (by simpa using k) k c,hW b hb,AddMonoidHom.zero_apply,map_zero]


lemma word_suffix (a : Exp r) (i : Fin r) :
    (word a).Perm ((word a).filter (· != i) ++ List.replicate (a i) i) := by
  apply List.perm_iff_count.mpr
  intro j
  rw [List.count_append,List.count_replicate]
  by_cases e : j = i
  · subst j
    have h : i ∉ (word a).filter (· != i) := by simp
    rw [List.count_eq_zero_of_not_mem h,count_word]
    simp
  · rw [List.count_filter (by simp [e])]
    simp [Ne.symm e]

def Vanishes {V : CW.{0}} (z : Homogeneous E V) := z.2 = 0

lemma actWord_zero {V : CW.{0}} (R : RingData E M.zeroCW) (g : Fin r → E.H 2 V)
    (l : List (Fin r)) (z : Homogeneous E V) (h : Vanishes z) : Vanishes (actWord R g l z) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    unfold Vanishes at ih ⊢
    simp only [actWord,cup,ih,map_zero]

theorem outside_box {R : RingData E M.zeroCW} (hc : CommutativeProducts (M := M) R)
    (x : E.H 2 (infiniteCW M)) (Y : Stage n) (a : Exp r) (ha : ¬ a ≤ n) (q t : ℤ)
    (h : q = t + weight a) : monomials R x Y a q t h = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp ha
  ext c
  change Vanishes (V := obj Y) (E := E) ⟨q,monomials R x Y a q t h c⟩
  unfold monomials
  rw [word_action,actWord_perm hc _ (word_suffix a i),actWord_append]
  apply actWord_zero (M := M)
  rw [← word_action R x (List.replicate (a i) i) _ t rfl c]
  exact power_zero R x Y i (a i) (lt_of_not_ge hi) _ t rfl c

open PageProducts (Pairing)

/-- The first-page data used to compute the leading class of each monomial. -/
structure Symbols (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M)) (Y : Stage n) where
  A : CoPage (pointCW M) E Y.G
  second : AHSS.CoSecond A
  limit : AHSS.CoLimit A
  μ : Pairing A.C A.C A.C
  prod : Limit R A μ
  var : Fin r → A.C.D 2 2
  var_eq : ∀ i, forgetRel A 2 2 (var i) = lifted (M := M) Y x i
  const : ∀ t, E.H t (pointCW M) → A.C.D 0 t
  const_eq : ∀ t c, forgetRel A 0 t (const t c) =
    E.pull t (X := obj Y) (Y := pointCW M) (terminal Y) c

variable {R : RingData E M.zeroCW} {x : E.H 2 (infiniteCW M)}

lemma symbols_exist (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M))
    (n : Exp r) (hr : 1 ≤ r) : ∃ Y : Stage n, Nonempty (CellIndex n Y.X) ∧ Nonempty (Symbols R x Y) := by
  obtain ⟨X,e,⟨I,_⟩,he⟩ := finite_model n hr
  obtain ⟨D,B,_,_,_,_,_,_,all⟩ := productsAHSS.2 E M.zeroCW R
  obtain ⟨_,hs,hl,_,⟨δ⟩,μ,hm,_⟩ := all X
  let Y : Stage n := ⟨X,e,D X⟩
  choose a ha using fun i => lift_variable (Y := Y) (M := M) (A := B X) hl x i
    (fun z hz => he M z hz i)
  choose b hb using fun t (c : E.H t (pointCW M)) =>
    lift_zero_column (Y := Y) (M := M) (A := B X) hl
      (E.pull t (X := obj Y) (Y := pointCW M) (terminal Y) c)
  exact ⟨Y,⟨I⟩,⟨B X,hs,hl,μ δ,(hm δ).2.2.2.2,a,ha,b,hb⟩⟩

namespace Symbols
variable (S : Symbols R x Y)

def symbol : ∀ (l : List (Fin r)) (p q t : ℤ), p = 2*l.length → q = t + 2*l.length →
    E.H t (pointCW M) → S.A.C.E p q
  | [], p, q, t, hp, hq, c => by
    have ep : p = 0 := by simpa using hp
    have eq : q = t := by simpa using hq
    clear hp hq
    subst p q
    exact j S.A.C 0 t (S.const t c)
  | i::l, p, q, t, hp, hq, c =>
    S.μ (show p = 2+2*l.length by simp only [List.length_cons,Nat.cast_succ] at hp; omega)
      (show q = 2+(t+2*l.length) by simp only [List.length_cons,Nat.cast_succ] at hq; omega)
      (j S.A.C 2 2 (S.var i)) (symbol l _ _ t rfl rfl c)

lemma symbol_lift (l : List (Fin r)) (p q t : ℤ) (hp : p = 2*l.length)
    (hq : q = t + 2*l.length) (c : E.H t (pointCW M)) :
    ∃ y, forgetRel S.A p q y = wordTerm R x Y l q t hq c ∧
      j S.A.C p q y = S.symbol l p q t hp hq c := by
  induction l generalizing p q with
  | nil =>
    have ep : p = 0 := by simpa using hp
    have eq : q = t := by simpa using hq
    subst ep eq
    refine ⟨S.const q c,?_,?_⟩
    · simpa only [wordTerm] using S.const_eq q c
    · simp only [symbol]
  | cons i l ih =>
    obtain ⟨f,hf,hμ⟩ := S.prod
    have ef : f = smashDiagonal (obj Y) := BasedMap.ext hf
    subst f
    obtain ⟨z,hz,hj⟩ := ih _ _ rfl rfl
    have a : p = 2+2*l.length := by simp only [List.length_cons,Nat.cast_succ] at hp; omega
    have b : q = 2+(t+2*l.length) := by simp only [List.length_cons,Nat.cast_succ] at hq; omega
    obtain ⟨w,hw,hk⟩ := hμ a b (S.var i) z
    refine ⟨w,?_,?_⟩
    · rw [hw,S.var_eq,hz]
      simp only [wordTerm,AddMonoidHom.comp_apply]
    · rw [hk,hj]
      simp only [symbol]


def column (p q : ℤ) (c : Block M E n p q) : S.A.C.E p q :=
  ∑ a : Layer n p, S.symbol (word (powers a.val)) p q (q-p)
    (a.property.symm.trans (word_weight _)) (by rw [← word_weight,a.property,sub_add_cancel]) (c a)

lemma column_lift (p q : ℤ) (c : Block M E n p q) :
    ∃ y, forgetHom S.A p q y = blockSum (monomials R x Y) p q c ∧
      j S.A.C p q y = S.column p q c := by
  choose z hz hj using fun a : Layer n p =>
    S.symbol_lift (word (powers a.val)) p q (q-p)
      (a.property.symm.trans (word_weight _)) (by rw [← word_weight,a.property,sub_add_cancel]) (c a)
  refine ⟨∑ a, z a,?_,?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => hz a)
  · rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => hj a)

lemma leading (h : ∀ p q, Function.Bijective (S.column p q)) :
    Leading (monomials R x Y) S.A := by
  choose z hz hj using S.column_lift
  have onto (p q : ℤ) : Function.Surjective (j S.A.C p q) := by
    intro y
    obtain ⟨c,rfl⟩ := (h p q).2 y
    exact ⟨_,hj p q c⟩
  intro p q
  have inj : Function.Injective (forgetHom S.A p q) :=
    injective_at onto (filteredTarget S.limit) p q
  let L : Block M E n p q →+ S.A.C.D p q := {
    toFun := z p q
    map_zero' := by
      apply inj
      rw [hz,map_zero]
      simp [blockSum]
    map_add' := by
      intro c d
      apply inj
      rw [hz,map_add,hz,hz]
      simp [blockSum,Finset.sum_add_distrib] }
  refine ⟨L,?_,hz p q⟩
  have eq : ⇑((j S.A.C p q).comp L) = S.column p q := funext (hj p q)
  rw [eq]
  exact h p q

end Symbols

theorem calculation_of_columns
    (basis : ∀ (M : ProjectiveModel) (E : Theory.{0}) (R : RingData E M.zeroCW),
      CommutativeProducts (M := M) R → ∀ (x : ComplexOrientation M E R.one)
      (r : ℕ), 1 ≤ r → r ≤ 3 → ∀ n : Exp r,
      ∃ (Y : Stage n) (S : Symbols R x.val Y), ∀ p q, Function.Bijective (S.column p q)) :
    FinitePowersSpec.calculation := by
  intro M E R hc x r hr h3
  choose Y S h using basis M E R hc x r hr h3
  refine ⟨Y,fun n => monomials R x.val (Y n),?_,fun _ _ l => monomial_truncation R x.val l⟩
  intro n
  have hl := (S n).leading (h n)
  refine ⟨?_,collapse_of_leading hl (S n).second (S n).limit⟩
  refine ⟨monomial_zero R x.val,?_,outside_box hc x.val (Y n),?_,free_basis hl (S n).limit⟩
  · intro i
    exact ⟨axisMap M (Y n) i,fun _ => rfl,monomial_variable R x.val i⟩
  · exact ⟨smashDiagonal _,smashDiagonal _,fun _ => rfl,fun _ => rfl,
      monomial_product hc x.val (Y n)⟩


namespace Symbols
variable (S : Symbols R x Y)

lemma column_negative (p q : ℤ) (hp : p < 0) : Function.Bijective (S.column p q) := by
  have empty : IsEmpty (Layer n p) := by
    constructor
    intro a
    have : 0 ≤ weight (powers a.val) := by unfold weight; positivity
    rw [a.property] at this
    omega
  have sub := E.reduced q (Y.G.L p).obj (AHSS.collapsed _ (fun _ hz =>
    (AHSS.emptySk Y.X hp hz).elim))
  refine ⟨fun a b _ => funext (fun i => isEmptyElim i),fun z => ⟨0,?_⟩⟩
  apply (S.A.b p q).injective
  exact sub.elim _ _

abbrev readCell (p : ℕ) (q : ℤ) :
    S.A.C.E p q ≃+ (Cell Y.X.X p → E.H (q-p) (pointCW M)) :=
  (S.A.e p q (q-p) (by omega)).trans
    (Incidence.coCoordinates Y.X p (E.H (q-p) (pointCW M))).symm

lemma readCell_apply (p : ℕ) (q : ℤ) (z : S.A.C.E p q) (i : Cell Y.X.X p) :
    S.readCell p q z i = value (X := Y.X) (M := E.H (q-p) (pointCW M)) i
      (S.A.e p q (q-p) (by omega) z) := by
  let G := ↥(E.H (q-p) (pointCW M))
  let l := Incidence.coCoordinates Y.X p G
  suffices aux : ∀ u, l.symm u i = value (X := Y.X) (M := G) i u from aux _
  intro u
  obtain ⟨v,rfl⟩ := l.surjective u
  rw [AddEquiv.symm_apply_apply]
  change v i = Finsupp.llift G ℤ ℤ _ v
    (Incidence.coordinates Y.X p (Incidence.basisCell Y.X i))
  unfold Incidence.basisCell
  rw [LinearEquiv.apply_symm_apply]
  exact (congrFun ((Finsupp.llift G ℤ ℤ _).symm_apply_apply v) i).symm

abbrev atExponent (p : ℕ) (q : ℤ) (a : Layer n p) (c : E.H (q-p) (pointCW M)) :=
  S.symbol (word (powers a.val)) p q (q-p) (a.property.symm.trans (word_weight _))
    (by rw [← word_weight,a.property,sub_add_cancel]) c

/-- Characteristic cochains, allowing either sign for the disk coordinates. -/
def CellFormula (I : CellIndex n Y.X) : Prop :=
  ∀ (p : ℕ) (q : ℤ) (a : Layer n p), ∃ u : ℤˣ,
    ∀ c i, S.readCell p q (S.atExponent p q a c) i =
      if I.layer p i = a then (u : ℤ) • c else 0

lemma columns_of_cells (I : CellIndex n Y.X) (h : S.CellFormula I) (p q : ℤ) :
    Function.Bijective (S.column p q) := by
  by_cases hp : p < 0
  · exact S.column_negative p q hp
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, p = k := ⟨p.toNat,by omega⟩
  choose u hu using h k q
  let e := I.layer k
  let D := fun a => Incidence.twist (u a) ↥(E.H (q-k) (pointCW M))
  have eq (c : Block M E n k q) (i : Cell Y.X.X k) :
      S.readCell k q (S.column k q c) i = D (e i) (c (e i)) := by
    change S.readCell k q (∑ a : Layer n k, S.atExponent k q a (c a)) i = _
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single (e i)]
    · rw [hu,ite_eq_left (show I.layer k i = e i from rfl)]
      rfl
    · intro b _ hb
      rw [hu,ite_eq_right (Ne.symm hb)]
    · simp
  constructor
  · intro c d hcd
    funext a
    obtain ⟨i,rfl⟩ := e.surjective a
    apply (D _).injective
    rw [← eq,← eq,hcd]
  · intro z
    refine ⟨fun a => (D a).symm (S.readCell k q z (e.symm a)),?_⟩
    apply (S.readCell k q).injective
    funext i
    rw [eq,e.symm_apply_apply,AddEquiv.apply_symm_apply]

end Symbols

section Concrete
open Incidence
variable {X : FinCW.{0}}

lemma vertex_map (G : Geometry X) (b : BasedMap (G.Q 0).obj.val pt)
    (hb : b.comp (AHSS.projection G 0) = constPt X) (i : Cell X.X 0) :
    (b.comp (G.co 0).f).comp (cellIn G i) = toPoint := by
  apply BasedMap.ext
  rintro ⟨_|_⟩
  · exact ((b.comp (G.co 0).f).comp (cellIn G i)).point_eq
  · let v : (sph 0).val := ULift.up true
    obtain he|⟨z,hz⟩ := casesPiece (G.L 0) (cellIn G i v)
    · have h := projectSame G i v
      erw [he,(cellOut G i).point_eq] at h
      exact Bool.false_ne_true (congrArg ULift.down h) |>.elim
    · change (b.comp (G.co 0).f) (cellIn G i v) = Sum.inl PUnit.unit
      rw [hz]
      have e := vertexValue (G := G) b hb z.property
      unfold coord at e
      rw [dite_eq_left z.property] at e
      exact e

lemma vertex_coefficient (G : Geometry X) (ε : ℕ → ℤˣ)
    (b : BasedMap (G.Q 0).obj.val pt) (hb : b.comp (AHSS.projection G 0) = constPt X)
    (q : ℤ) (c : E.H q star) (i : Cell X.X 0) :
    value (X := X) (M := E.H q star) i
      (coColumn G ε E 0 q q (by omega)
        (j (coCouple G E).C 0 q (pull E q (G.Q 0).obj star b c))) = (ε 0 : ℤ) • c := by
  refine (coEval G E (cs ε E 0 q q (by omega)) _ i).trans ?_
  erw [unitOnLayer b,← pullComp,vertex_map G b hb,← shiftZero]
  apply (cs ε E 0 q q (by omega)).symm_apply_eq.mpr
  rcases Int.units_eq_one_or (ε 0) with h|h <;> simp [cs,h,twist_apply]

abbrev chartStage (n : Exp r) (X : FinCW.{0}) (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) :
    Stage n := ⟨X,e,geometry X⟩

variable (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i)))
  (ε : ℕ → ℤˣ) (hd : BoundaryDegrees (geometry X) ε) (δ : Diagonal X)
  (b : BasedMap ((geometry X).Q 0).obj.val pt) (hb : b.comp (AHSS.projection (geometry X) 0) = constPt X)

def concrete (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M))
    (v : Fin r → (coCouple (geometry X) E).C.D 2 2)
    (hv : ∀ i, forgetRel (coPage (geometry X) ε E hd) 2 2 (v i) =
      lifted (M := M) (chartStage n X e) x i)
    (δ : Diagonal X) (h : b.comp (AHSS.projection (geometry X) 0) = constPt X) :
    Symbols R x (chartStage n X e) where
  A := coPage (geometry X) ε E hd
  second := AHSS.coSecond _
  limit := AHSS.coLimit _ ε E hd
  μ := internalPair R geometry δ
  prod := limitProduct R geometry δ ε hd
  var := v
  var_eq := hv
  const t c := pull E t ((geometry X).Q 0).obj star b c
  const_eq t c := by
    have eq := pullComp E t (A := AHSS.whole (geometry X)) (X := ((geometry X).Q 0).obj)
      (Z := star) (AHSS.projection (geometry X) 0) b c
    rw [h] at eq
    exact eq.symm

end Concrete

def occurrences (l : List (Fin r)) : Exp r := fun i => l.count i

lemma occurrences_word (a : Exp r) : occurrences (word a) = a :=
  funext (count_word a)

lemma occurrences_cons (i : Fin r) (l : List (Fin r)) :
    occurrences (i::l) = variableExp i + occurrences l := by
  funext j
  by_cases h : i = j
  · subst j
    simp [occurrences,variableExp,add_comm]
  · simp [occurrences,variableExp,h,Pi.single_apply,Ne.symm h]

namespace Symbols
variable (S : Symbols R x Y) (I : CellIndex n Y.X)

def Mark {p : ℕ} {q t : ℤ} (h : q = p+t) (a : Exp r)
    (z : S.A.C.E p q) (c : E.H t (pointCW M)) : Prop :=
  ∀ i : Cell Y.X.X p,
    value (X := Y.X) (M := E.H t (pointCW M)) i (S.A.e p q t h z) =
      if powers (I.layer p i).val = a then c else 0

def Start : Prop :=
  ∃ u : ℤˣ, ∀ q (c : E.H q (pointCW M)),
    S.Mark I (p := 0) (q := q) (t := q) (by omega) 0
      (j S.A.C 0 q (S.const q c)) ((u : ℤ) • c)

def Step : Prop :=
  ∀ (p : ℕ) (q t : ℤ) (h : q = p+t) (a : Exp r) (i : Fin r),
    weight a = p → variableExp i + a ≤ n →
    ∃ u : ℤˣ, ∀ (z : S.A.C.E p q) (c : E.H t (pointCW M)),
      S.Mark I h a z c →
      S.Mark I (p := p+2) (q := 2+q) (t := t) (by omega) (variableExp i + a)
        (S.μ (by omega) rfl (j S.A.C 2 2 (S.var i)) z) ((u : ℤ) • c)

lemma occurrences_weight (l : List (Fin r)) : weight (occurrences l) = 2*l.length := by
  induction l with
  | nil => simp [occurrences,weight]
  | cons i l ih =>
    rw [occurrences_cons]
    have hv : weight (variableExp i) = 2 := by simp [weight,variableExp,Pi.single_apply]
    simp only [weight,Pi.add_apply,Nat.cast_add,Finset.sum_add_distrib,List.length_cons,
      Nat.cast_succ] at hv ih ⊢
    omega

lemma symbol_cons_at (i : Fin r) (l : List (Fin r)) (p q t k : ℤ) (d : k = 2*l.length)
    (hp : p = 2*(i::l).length) (hq : q = t+2*(i::l).length) (c : E.H t (pointCW M)) :
    S.symbol (i::l) p q t hp hq c =
      S.μ (show p = 2+k by simp only [List.length_cons,Nat.cast_succ] at hp; omega)
        (show q = 2+(t+2*l.length) by simp only [List.length_cons,Nat.cast_succ] at hq; omega)
        (j S.A.C 2 2 (S.var i)) (S.symbol l k _ t d rfl c) := by
  subst k
  simp only [symbol]

lemma marked_word (h0 : S.Start I) (hs : S.Step I) (l : List (Fin r))
    (hl : occurrences l ≤ n) (p : ℕ) (q t : ℤ)
    (hp : (p : ℤ) = 2*l.length) (hq : q = t + 2*l.length) :
    ∃ u : ℤˣ, ∀ c : E.H t (pointCW M),
      S.Mark I (p := p) (q := q) (t := t) (by omega) (occurrences l)
        (S.symbol l p q t hp hq c) ((u : ℤ) • c) := by
  induction l generalizing p q with
  | nil =>
    have ep : p = 0 := by simpa using hp
    have eq : q = t := by simpa using hq
    subst ep eq
    obtain ⟨u,hu⟩ := h0
    refine ⟨u,fun c => ?_⟩
    have he : occurrences ([] : List (Fin r)) = 0 := by ext; simp [occurrences]
    rw [he]
    simpa only [symbol] using hu q c
  | cons i l ih =>
    rw [occurrences_cons] at hl ⊢
    have ht : occurrences l ≤ n := le_trans (le_add_self) hl
    let k : ℕ := 2*l.length
    have hk : (k : ℤ) = 2*l.length := by simp [k]
    obtain ⟨v,hv⟩ := ih ht k _ hk rfl
    obtain ⟨u,hu⟩ := hs k (t + 2*l.length) t (by omega) (occurrences l) i
      ((occurrences_weight l).trans hk.symm) hl
    have ep : p = k+2 := by simp only [List.length_cons,Nat.cast_succ] at hp; omega
    have eq : q = 2+(t+2*l.length) := by simp only [List.length_cons,Nat.cast_succ] at hq; omega
    subst ep eq
    refine ⟨u*v,fun c => ?_⟩
    rw [Units.val_mul,mul_smul]
    have hh := hu _ _ (hv c)
    rw [symbol_cons_at S i l _ _ t _ hk _ _ c]
    exact hh

lemma powers_inj {a b : Box n} (h : powers a = powers b) : a = b :=
  funext fun i => Fin.ext (congrFun h i)

lemma formula_of_step (h0 : S.Start I) (hs : S.Step I) : S.CellFormula I := by
  intro p q a
  have hp := a.property.symm.trans (word_weight _)
  have hq : q = q-p+2*(word (powers a.val)).length := by omega
  have hl : occurrences (word (powers a.val)) ≤ n := by
    rw [occurrences_word]
    exact fun i => Nat.le_of_lt_succ (a.val i).isLt
  obtain ⟨u,hu⟩ := S.marked_word I h0 hs _ hl p q (q-p) hp hq
  refine ⟨u,fun c i => ?_⟩
  rw [S.readCell_apply]
  refine (hu c i).trans ?_
  rw [occurrences_word]
  have he : powers (I.layer p i).val = powers a.val ↔ I.layer p i = a :=
    ⟨fun h => Subtype.ext (powers_inj h),fun h => by rw [h]⟩
  simp only [he]

end Symbols

lemma zero_layer (a : Layer n 0) : powers a.val = 0 := by
  funext i
  have h := a.property
  unfold weight at h
  have hle := Finset.single_le_sum (f := fun j => (powers a.val j : ℤ))
    (fun _ _ => by positivity) (Finset.mem_univ i)
  change powers a.val i = 0
  omega

open Incidence in
lemma concrete_exists (R : RingData E M.zeroCW) (x : E.H 2 (infiniteCW M))
    (n : Exp r) (hr : 1 ≤ r) :
    ∃ (Y : Stage n) (I : CellIndex n Y.X) (S : Symbols R x Y), S.Start I ∧
      ∃ (δ : Diagonal Y.X) (ε : ℕ → ℤˣ), Ordinary R S.A S.μ δ (smashDiagonal star) ε splitting := by
  obtain ⟨X,e,⟨I,_⟩,he⟩ := finite_model n hr
  obtain ⟨ε,_,hε⟩ := orientations.{0}
  obtain ⟨δ⟩ := diagonal X
  obtain ⟨b,hb⟩ := unitLift (geometry X)
  let A := coPage (geometry X) ε E (hε _)
  choose v hv using fun i => lift_variable (Y := chartStage n X e) (M := M) (A := A)
    (AHSS.coLimit _ ε E (hε _)) x i (fun z hz => he M z hz i)
  let S := concrete (X := X) (n := n) (M := M) e ε (hε _) b R x v hv δ hb
  refine ⟨chartStage n X e,I,S,?_,δ,ε,ordinary R geometry δ splitting ε (hε _)⟩
  refine ⟨ε 0,fun q c i => ?_⟩
  rw [ite_eq_left (zero_layer _)]
  exact vertex_coefficient (E := E) (geometry X) ε b hb q c i


namespace Symbols
variable (S : Symbols R x Y) (I : CellIndex n Y.X)

lemma find_cell (p : ℕ) (a : Exp r) (ha : a ≤ n) (hp : weight a = p) :
    ∃ i : Cell Y.X.X p, powers (I.layer p i).val = a := by
  let b : Box n := fun j => ⟨a j,Nat.lt_succ_of_le (ha j)⟩
  have h : powers b = a := rfl
  obtain ⟨i,hi⟩ := (I.layer p).surjective ⟨b,by rw [h,hp]⟩
  exact ⟨i,by rw [hi]; exact h⟩

lemma mark_unique {p : ℕ} {q t : ℤ} {h : q = p+t} {a : Exp r} {z w : S.A.C.E p q}
    {c : E.H t (pointCW M)} (hmark : S.Mark I h a z c) {i : Cell Y.X.X p}
    (hi : powers (I.layer p i).val = a)
    (hw : ∀ j, value (X := Y.X) (M := E.H t (pointCW M)) j (S.A.e p q t h w) =
      Finsupp.single i (1 : ℤ) j • c) : z = w := by
  apply (S.A.e p q t h).injective
  apply Incidence.coExt (B := Y.X) (s := p) (A := E.H t (pointCW M))
  intro j
  refine (hmark j).trans (Eq.trans ?_ (hw j).symm)
  by_cases he : j = i
  · subst j
    simp [hi]
  · have hn : powers (I.layer p j).val ≠ a := fun e =>
      he ((I.layer p).injective (Subtype.ext (powers_inj (e.trans hi.symm))))
    simp [hn,Finsupp.single_eq_of_ne he]

def Normalized : Prop :=
  ∀ i : Fin r, variableExp i ≤ n → ∃ u : ℤˣ,
    S.Mark I (p := 2) (q := 2) (t := 0) (by decide) (variableExp i)
      (j S.A.C 2 2 (S.var i)) ((u : ℤ) • R.one)

def DiagonalEntries (δ : Diagonal Y.X) : Prop :=
  ∀ (C : CellMaps Y.G) (p : ℕ) (i : Cell Y.X.X 2) (j : Cell Y.X.X p),
    let a := powers (I.layer 2 i).val + powers (I.layer p j).val
    a ≤ n → ∃ u : ℤˣ, ∀ (k : Cell Y.X.X (p+2)) (d : ℤ),
      Entry C δ splitting i j k d → d = if powers (I.layer (p+2) k).val = a then (u : ℤ) else 0

lemma change_product_degree {p : ℕ} {q t : ℤ} (h : q = p+(0+t)) (z : S.A.C.E p q)
    (k : Cell Y.X.X p) (a : E.H 0 (pointCW M)) (c : E.H t (pointCW M)) (d e : ℤ)
    (hv : value (X := Y.X) (M := E.H (0+t) (pointCW M)) k (S.A.e p q (0+t) h z) =
      d • e • R.prod (smashDiagonal (pointCW M)) rfl a c)
    (m : ℤ) (hm : m = 0+t) :
    value (X := Y.X) (M := E.H m (pointCW M)) k (S.A.e p q m (by omega) z) =
      d • e • R.prod (smashDiagonal (pointCW M)) hm a c := by
  subst m
  exact hv

lemma unit_at_point (R : RingData E M.zeroCW) {t : ℤ} (c : E.H t (pointCW M)) :
    R.prod (smashDiagonal (pointCW M)) (show t = 0+t by omega) R.one c = c := by
  apply R.leftUnit
  intro z
  cases z with
  | inl => rfl
  | inr =>
    exact (unitLeft (pointCW M)).point_eq.symm

theorem step_of_entries (hn : S.Normalized I) {δ : Diagonal Y.X} {ε : ℕ → ℤˣ}
    (ho : Ordinary R S.A S.μ δ (smashDiagonal (pointCW M)) ε splitting)
    (hd : DiagonalEntries I δ) : S.Step I := by
  obtain ⟨C,single,hs,_,hm⟩ := ho
  intro p q t h a i ha hi
  have hi' : variableExp i ≤ n := le_trans le_self_add hi
  obtain ⟨v,hv⟩ := hn i hi'
  obtain ⟨j₁,hj₁⟩ := find_cell I 2 (variableExp i) hi'
    (by simp [weight,variableExp,Pi.single_apply])
  obtain ⟨j₂,hj₂⟩ := find_cell I p a (le_trans le_add_self hi) ha
  obtain ⟨w,hw⟩ := hd C p j₁ j₂ (by rw [hj₁,hj₂]; exact hi)
  refine ⟨ε (p+2) * w * ε p * ε 2 * v,?_⟩
  intro z c hz k
  have h₁ := S.mark_unique I hv hj₁ (hs (p := 2) (by decide) j₁ _)
  have h₂ := S.mark_unique I hz hj₂ (hs h j₂ c)
  rw [h₁,h₂]
  obtain ⟨d,hed,ev⟩ := hm j₁ j₂ k
  have ec := ev (n := 2) (t := 0) (by decide) h ((v : ℤ) • R.one) c
  simp only [PageProducts.sign,zero_mul,Int.zero_emod,ite_true] at ec
  have eq := S.change_product_degree _ _ k _ _ _ _ ec t (by omega)
  have de := hw k d hed
  rw [hj₁,hj₂] at de
  refine eq.trans ?_
  rw [map_zsmul,map_zsmul,AddMonoidHom.smul_apply,map_zsmul,AddMonoidHom.smul_apply,unit_at_point R,de]
  simp only [Units.val_mul,mul_smul]
  split <;> simp

end Symbols

theorem calculation_of_entries
    (geom : ∀ (M : ProjectiveModel) (E : Theory.{0}) (R : RingData E M.zeroCW),
      CommutativeProducts (M := M) R → ∀ (x : ComplexOrientation M E R.one)
      (r : ℕ), 1 ≤ r → r ≤ 3 → ∀ n : Exp r,
      ∃ (Y : Stage n) (I : CellIndex n Y.X) (S : Symbols R x.val Y),
        S.Start I ∧ S.Normalized I ∧ ∃ (δ : Diagonal Y.X) (ε : ℕ → ℤˣ),
          Ordinary R S.A S.μ δ (smashDiagonal (pointCW M)) ε splitting ∧
          Symbols.DiagonalEntries I δ) : FinitePowersSpec.calculation := by
  apply calculation_of_columns
  intro M E R hc x r hr h3 n
  obtain ⟨Y,I,S,h0,hn,δ,ε,ho,hd⟩ := geom M E R hc x r hr h3 n
  exact ⟨Y,S,S.columns_of_cells I (S.formula_of_step I h0 (S.step_of_entries I hn ho hd))⟩


theorem point_product (R : RingData E M.zeroCW) (hc : CommutativeProducts (M := M) R)
    (x : ComplexOrientation M E R.one) (r : ℕ) (hr : 1 ≤ r) :
    ∃ Y : Stage (0 : Exp r), Polynomial R x (monomials R x.val Y) ∧
      Collapse (monomials R x.val Y) := by
  obtain ⟨Y,I,S,h0,_⟩ := concrete_exists R x.val (0 : Exp r) hr
  have hs : S.Step I := by
    intro p q t h a i ha hi
    have bad := hi i
    simp [variableExp] at bad
  have hl := S.leading (S.columns_of_cells I (S.formula_of_step I h0 hs))
  refine ⟨Y,?_,collapse_of_leading hl S.second S.limit⟩
  refine ⟨monomial_zero R x.val,?_,outside_box hc x.val Y,?_,free_basis hl S.limit⟩
  · intro i
    exact ⟨axisMap M Y i,fun _ => rfl,monomial_variable R x.val i⟩
  · exact ⟨smashDiagonal _,smashDiagonal _,fun _ => rfl,fun _ => rfl,
      monomial_product hc x.val Y⟩


section TwoCell
open CategoryTheory
open Incidence
open scoped unitInterval in

lemma axis_descend (M : ProjectiveModel) (Y : Stage n) (i : Fin r)
    (hb : ∀ z : Y.X.X, z ∈ sk Y.X 1 → ComplexProjectiveSpec.stage (n i) (Y.chart z i) =
        (infiniteCW M).val.point) :
    ∃ f : BasedMap (Y.G.Q 2).obj.val (infiniteCW M).val,
      f.comp (AHSS.projection Y.G 2) = axisMap M Y i ∧
      ∀ z, f ((Y.G.Q 2).atPt z) = ComplexProjectiveSpec.stage (n i) (Y.chart z.val i) := by
  let H : C(I × ↥(Set.univ : Set Y.X.X),(infiniteCW M).val) :=
    ⟨fun z => ComplexProjectiveSpec.stage (n i) (Y.chart z.2.val i),
      (ComplexProjectiveSpec.stage (n i)).continuous.comp ((continuous_apply i).comp
        (Y.chart.continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩
  obtain ⟨L,hL,hp⟩ := descendFamily (Y.G.Q 2) H (fun _ z hz => hb z.val hz)
  let f : BasedMap (Y.G.Q 2).obj.val (infiniteCW M).val :=
    ⟨⟨fun z => L (0,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, hp 0⟩
  refine ⟨f,?_,hL 0⟩
  apply BasedMap.ext
  rintro (z|⟨⟩)
  · change f ((Y.G.rel 2).fromCone (coneInclusion (IncidenceSpec.incl Y.X 2) (.inl z))) = _
    rw [Y.G.proj]
    exact hL 0 _
  · exact (f.comp (AHSS.projection Y.G 2)).point_eq

abbrev standardBottom (M : ProjectiveModel) : BasedMap (sph 2).val (infiniteCW M).val :=
  (bottomCell M).comp (suspMap (suspMap toPoint))

lemma bottom_value (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one) :
    pull E 2 (sph 2) (infiniteCW M) (standardBottom M) x.val =
      coShift E 0 2 2 (by decide) R.one := by
  have hx := x.property
  unfold IsOrientation at hx
  have h₁ := E.natural 0 (X := sph 0) (Y := pointCW M) toPoint (sphereObj 1) M.oneCW R.one
  have h₂ := E.natural 1 (X := sph 1) (Y := Susp (pointCW M) M.oneCW)
    (suspMap toPoint) (sphereObj 2) M.twoCW (E.shift 0 (pointCW M) M.oneCW R.one)
  rw [standardBottom,pullComp E 2 (X := sphereCW M)]
  unfold pull
  rw [hx]
  refine h₂.symm.trans ?_
  erw [← h₁]
  rw [coShift,coShift,coShift]
  rfl

open JointTopology.Homotopy.HDiskClass.Spec (H) in
lemma sphere_unit (f g : EndSphere.{0} 2) (h : g.comp f = .id _) :
    ∃ u : ℤˣ, ∀ (E : Theory.{0}) (x : E.H 2 (sph 2)),
      pull E 2 (sph 2) (sph 2) f x = (u : ℤ) • x := by
  obtain ⟨z,hz⟩ := sphereAction.{0} 0
  let a : ℤ := z ((H 2).map (TopCat.ofHom f.hom) (z.symm 1))
  let b : ℤ := z ((H 2).map (TopCat.ofHom g.hom) (z.symm 1))
  have ha : (H 2).map (TopCat.ofHom f.hom) (z.symm 1) = a • z.symm 1 := by
    apply z.injective
    rw [map_zsmul,z.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one]
  have hg : (H 2).map (TopCat.ofHom g.hom) ((H 2).map (TopCat.ofHom f.hom) (z.symm 1)) =
      z.symm 1 := by
    have hh : TopCat.ofHom f.hom ≫ TopCat.ofHom g.hom = 𝟙 _ := by
      change TopCat.ofHom (g.comp f).hom = _
      rw [h]
      rfl
    have e := congrArg (fun m => (H 2).map m) hh
    simp only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] at e
    exact congrArg (fun m => m (z.symm 1)) e
  have eq : a*b = 1 := by
    rw [ha,map_zsmul] at hg
    have e := congrArg z hg
    rw [map_zsmul,z.apply_symm_apply,zsmul_eq_mul,Int.cast_id] at e
    exact e
  exact ⟨⟨a,b,eq,(mul_comm _ _).trans eq⟩,fun T c => (hz f).1 T 2 c⟩


/-- The geometric information needed on a single two-cell. -/
def OnBottom (M : ProjectiveModel) (f : BasedMap (sph 2).val (infiniteCW M).val) : Prop :=
  ∃ a b : EndSphere.{0} 2, b.comp a = .id _ ∧ f = (standardBottom M).comp a

lemma oriented_value (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one)
    (f : BasedMap (sph 2).val (infiniteCW M).val) (hf : OnBottom M f) :
    ∃ u : ℤˣ, pull E 2 (sph 2) (infiniteCW M) f x.val =
      (u : ℤ) • coShift E 0 2 2 (by decide) R.one := by
  obtain ⟨a,b,h,rfl⟩ := hf
  obtain ⟨u,hu⟩ := sphere_unit a b h
  refine ⟨u,?_⟩
  rw [pullComp E 2 (X := sph 2),hu,bottom_value R x]

lemma cellular_axis {X : FinCW.{0}} (G : Geometry X) (ε : ℕ → ℤˣ)
    (f : BasedMap (G.Q 2).obj.val (infiniteCW M).val) (i : Cell X.X 2)
    (x : E.H 2 (infiniteCW M)) :
    value (X := X) (M := E.H 0 star) i
      (coColumn G ε E 2 2 0 (by decide)
        (j (coCouple G E).C 2 2 (pull E 2 (G.Q 2).obj (infiniteCW M) f x))) =
    (cs ε E 2 2 0 (by decide)).symm
      (pull E 2 (sph 2) (infiniteCW M) (f.comp ((G.co 2).f.comp (cellIn G i))) x) := by
  refine (coEval G E (cs ε E 2 2 0 (by decide)) _ i).trans ?_
  rw [pullComp E 2 (X := (G.Q 2).obj),pullComp E 2 (X := (G.L 2).obj)]
  rfl

def BottomCells (M : ProjectiveModel) (Y : Stage n) (I : CellIndex n Y.X)
    (f : Fin r → BasedMap (Y.G.Q 2).obj.val (infiniteCW M).val) : Prop :=
  ∀ i : Fin r, variableExp i ≤ n → ∀ a : Cell Y.X.X 2,
    let g := (f i).comp ((Y.G.co 2).f.comp (cellIn Y.G a))
    (powers (I.layer 2 a).val = variableExp i → OnBottom M g) ∧
    (powers (I.layer 2 a).val ≠ variableExp i → g = .const _ _)

lemma normalized_axis (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one)
    (Y : Stage n) (I : CellIndex n Y.X) (ε : ℕ → ℤˣ)
    (f : Fin r → BasedMap (Y.G.Q 2).obj.val (infiniteCW M).val)
    (h : BottomCells M Y I f) (i : Fin r) (hi : variableExp i ≤ n) :
    ∃ u : ℤˣ, ∀ a : Cell Y.X.X 2,
      value (X := Y.X) (M := E.H 0 star) a
        (coColumn Y.G ε E 2 2 0 (by decide)
          (j (coCouple Y.G E).C 2 2 (pull E 2 (Y.G.Q 2).obj (infiniteCW M) (f i) x.val))) =
      if powers (I.layer 2 a).val = variableExp i then (u : ℤ) • R.one else 0 := by
  obtain ⟨b,hb⟩ := Symbols.find_cell I 2 (variableExp i) hi
    (by simp [weight,variableExp,Pi.single_apply])
  obtain ⟨v,hv⟩ := oriented_value R x _ ((h i hi b).1 hb)
  refine ⟨ε 2 * v,fun a => ?_⟩
  rw [cellular_axis]
  split
  next ha =>
    have eq : a = b := (I.layer 2).injective (Subtype.ext (Symbols.powers_inj (ha.trans hb.symm)))
    subst a
    rw [hv]
    apply (cs ε E 2 2 0 (by decide)).symm_apply_eq.mpr
    rcases Int.units_eq_one_or (ε 2) with hε|hε <;> simp [cs,hε,twist_apply]
  next ha =>
    rw [(h i hi a).2 ha,pullZero,map_zero]


/-- These are conditions just on maps between spaces and integral sphere degrees. -/
def CellGeometry (M : ProjectiveModel) (n : Exp r) : Prop :=
  ∃ (X : FinCW.{0}) (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X)
    (δ : Diagonal X) (f : Fin r → BasedMap ((geometry X).Q 2).obj.val (infiniteCW M).val),
    (∀ i, (f i).comp (AHSS.projection (geometry X) 2) = axisMap M (chartStage n X e) i) ∧
    BottomCells M (chartStage n X e) I f ∧
    Symbols.DiagonalEntries (Y := chartStage n X e) I δ

theorem calculation_of_ring_geometry (geom : ∀ (M : ProjectiveModel) (E : Theory.{0}) (_ : RingData E M.zeroCW) (r : ℕ), 1 ≤ r → r ≤ 3 →
    ∀ n : Exp r, CellGeometry M n) : FinitePowersSpec.calculation := by
  apply calculation_of_entries
  intro M E R _ x r hr h3 n
  obtain ⟨X,e,I,δ,f,hf,hbottom,hdeg⟩ := geom M E R r hr h3 n
  obtain ⟨ε,_,hε⟩ := orientations.{0}
  obtain ⟨b,hb⟩ := unitLift (geometry X)
  let A := coPage (geometry X) ε E (hε _)
  let v := fun i => pull E 2 ((geometry X).Q 2).obj (infiniteCW M) (f i) x.val
  have hv (i) : forgetRel A 2 2 (v i) = lifted (M := M) (chartStage n X e) x.val i := by
    have h := pullComp E 2 (A := AHSS.whole (geometry X)) (X := ((geometry X).Q 2).obj)
      (Z := infiniteCW M) (AHSS.projection (geometry X) 2) (f i) x.val
    rw [hf] at h
    exact h.symm
  let S := concrete (X := X) (n := n) (M := M) e ε (hε _) b R x.val v hv δ hb
  refine ⟨chartStage n X e,I,S,?_,?_,δ,ε,ordinary R geometry δ splitting ε (hε _),hdeg⟩
  · refine ⟨ε 0,fun q c i => ?_⟩
    rw [ite_eq_left (zero_layer _)]
    exact vertex_coefficient (E := E) (geometry X) ε b hb q c i
  · intro i hi
    exact normalized_axis R x (chartStage n X e) I ε f hbottom i hi

theorem calculation_of_geometry (geom : ∀ (M : ProjectiveModel) (r : ℕ), 1 ≤ r → r ≤ 3 →
    ∀ n : Exp r, CellGeometry M n) : FinitePowersSpec.calculation :=
  calculation_of_ring_geometry (fun M _ _ => geom M)


open Topology

open scoped unitInterval in
lemma suspend_inverse {A B : BasedSpace.{0}} (a : BasedMap A B) (b : BasedMap B A)
    (h : Function.LeftInverse b a) : Function.LeftInverse (suspMap b) (suspMap a) := by
  intro z
  obtain ⟨⟨t,x⟩,rfl⟩ := (show Function.Surjective
    (fun p : I × A => suspMk A p.1 p.2) from isQuotientMap_quot_mk.surjective) z
  exact congrArg (suspMk A t) (h x)

def doublePoint : (sph 2).val ≃ₜ suspension (suspension S0) :=
  let a := forward (A := star) (X := sph 0) pointHomeo rfl
  { toFun := suspMap (suspMap toPoint)
    invFun := suspMap (suspMap a)
    left_inv := suspend_inverse _ _ (suspend_inverse _ _ pointHomeo.apply_symm_apply)
    right_inv := suspend_inverse _ _ (suspend_inverse _ _ pointHomeo.symm_apply_apply)
    continuous_toFun := (suspMap (suspMap toPoint)).hom.continuous
    continuous_invFun := (suspMap (suspMap a)).hom.continuous }

lemma standard_embedding (M : ProjectiveModel) : IsEmbedding (standardBottom M) := by
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  obtain ⟨_,_,_,he,_⟩ := S.stages 2
  exact he.comp (M.chart.isEmbedding.comp doublePoint.isEmbedding)

lemma standard_range (M : ProjectiveModel) :
    Set.range (standardBottom M) = Set.range (ComplexProjectiveSpec.stage 1) := by
  change Set.range ((ComplexProjectiveSpec.stage 1) ∘ (M.chart ∘ doublePoint)) = _
  rw [Set.range_comp, (M.chart.surjective.comp doublePoint.surjective).range_eq,Set.image_univ]

lemma onBottom_of_range (M : ProjectiveModel) (f : BasedMap (sph 2).val (infiniteCW M).val)
    (hin : Function.Injective f)
    (hr : Set.range f = Set.range (ComplexProjectiveSpec.stage 1)) : OnBottom M f := by
  rw [← standard_range M] at hr
  have hs := standard_embedding M
  choose a ha using fun z => (show ∃ w, standardBottom M w = f z from
    Set.ext_iff.mp hr (f z) |>.mp (Set.mem_range_self z))
  have inj : Function.Injective a := fun i j h => hin <|
    (ha i).symm.trans ((congrArg (standardBottom M) h).trans (ha j))
  have surj : Function.Surjective a := by
    intro w
    have hw : standardBottom M w ∈ Set.range f := hr.symm ▸ Set.mem_range_self w
    obtain ⟨z,hz⟩ := hw
    exact ⟨z,hs.injective ((ha z).trans hz)⟩
  letI : CompactSpace (sph 2).val := sphereCompact 2
  letI : T2Space (sph 2).val := (sphereObj 2).2.some.val.hausdorff
  have cont : Continuous a :=
    hs.continuous_iff.mpr (f.hom.continuous.congr fun z => (ha z).symm)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ⟨inj,surj⟩) cont
  have base : e (sph 2).val.point = (sph 2).val.point :=
    hs.injective ((ha _).trans (f.point_eq.trans (standardBottom M).point_eq.symm))
  exact ⟨forward (A := sph 2) (X := sph 2) e base,backward (A := sph 2) (X := sph 2) e base,
    BasedMap.ext e.symm_apply_apply,BasedMap.ext fun z => (ha z).symm⟩


open IncidenceIntegral (diskSphere layerPair)
lemma disk_rep {p : ℕ} (z : (sph.{0} p).val) (h : z ≠ (sph p).val.point) :
    ∃ v : OpenDisk p, diskSphere p (interiorInclusion p v) = z := by
  obtain ⟨a|a,ha⟩ := (diskPlusQuot.{0} p).surjective z
  · exact (h ha.symm).elim
  change diskSphere p a = z at ha
  have hn : a.val ∉ P202.Cellular.Sphere p := fun e => h (ha.symm.trans ((diskBoundary a).mpr e))
  have hv := a.property
  rw [Metric.mem_sphere] at hn
  rw [Metric.mem_closedBall] at hv
  exact ⟨⟨a.val,Metric.mem_ball.mpr (lt_of_le_of_ne hv hn)⟩,ha⟩

lemma disk_ne {p : ℕ} (v : OpenDisk p) :
    diskSphere.{0} p (interiorInclusion p v) ≠ (sph p).val.point := by
  intro h
  have he := (diskBoundary _).mp h
  rw [Metric.mem_sphere] at he
  exact (Metric.mem_ball.mp v.property).ne he

lemma onBottom_of_cell {X : FinCW.{0}} (M : ProjectiveModel) (c : Cell X.X 2)
    (F : X.X → LineSpaces.Infinite ℂ) (f : BasedMap (sph 2).val (infiniteCW M).val)
    (hf : ∀ v : OpenDisk 2, f (diskSphere 2 (interiorInclusion 2 v)) = F (interiorMap X.X 2 c v))
    (hb : Set.BijOn F (openCell X.X 2 c)
      (Set.range (ComplexProjectiveSpec.stage 1) \ {(infiniteCW M).val.point})) :
    OnBottom M f := by
  have hmem (z : (sph 2).val) (hz : z ≠ (sph 2).val.point) :
      f z ∈ Set.range (ComplexProjectiveSpec.stage 1) \ {(infiniteCW M).val.point} := by
    obtain ⟨v,rfl⟩ := disk_rep z hz
    rw [hf]
    exact hb.mapsTo ⟨v,rfl⟩
  apply onBottom_of_range
  · intro z w he
    by_cases hz : z = (sph 2).val.point
    · by_cases hw : w = (sph 2).val.point
      · exact hz.trans hw.symm
      exact ((hmem w hw).2 (he.symm.trans ((congrArg f hz).trans f.point_eq))).elim
    by_cases hw : w = (sph 2).val.point
    · exact ((hmem z hz).2 (he.trans ((congrArg f hw).trans f.point_eq))).elim
    obtain ⟨v,rfl⟩ := disk_rep z hz
    obtain ⟨u,rfl⟩ := disk_rep w hw
    rw [hf,hf] at he
    have e := hb.injOn ⟨v,rfl⟩ ⟨u,rfl⟩ he
    rw [(CWStructure.interior_embedding 2 c).injective e]
  · apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      by_cases h : z = (sph 2).val.point
      · rw [h,f.point_eq,← standard_range M]
        exact ⟨_,(standardBottom M).point_eq⟩
      exact (hmem z h).1
    · intro z hz
      by_cases h : z = (infiniteCW M).val.point
      · exact ⟨_,f.point_eq.trans h.symm⟩
      obtain ⟨_,⟨v,rfl⟩,hv⟩ := hb.surjOn ⟨hz,h⟩
      exact ⟨_,(hf v).trans hv⟩

def OpenAxes (M : ProjectiveModel) (Y : Stage n) (I : CellIndex n Y.X) : Prop :=
  ∀ i : Fin r, variableExp i ≤ n → ∀ a : Cell Y.X.X 2,
    let F := fun z => ComplexProjectiveSpec.stage (n i) (Y.chart z i)
    (powers (I.layer 2 a).val = variableExp i →
      Set.BijOn F (openCell Y.X.X 2 a)
        (Set.range (ComplexProjectiveSpec.stage 1) \ {(infiniteCW M).val.point})) ∧
    (powers (I.layer 2 a).val ≠ variableExp i →
      ∀ z ∈ openCell Y.X.X 2 a, F z = (infiniteCW M).val.point)

lemma bottom_of_open (M : ProjectiveModel) (Y : Stage n) (I : CellIndex n Y.X)
    (h : OpenAxes M Y I)
    (hb : ∀ i z, z ∈ sk Y.X 1 → ComplexProjectiveSpec.stage (n i) (Y.chart z i) =
      (infiniteCW M).val.point) :
    ∃ f : Fin r → BasedMap (Y.G.Q 2).obj.val (infiniteCW M).val,
      (∀ i, (f i).comp (AHSS.projection Y.G 2) = axisMap M Y i) ∧ BottomCells M Y I f := by
  choose f hf hq using fun i => axis_descend M Y i (hb i)
  refine ⟨f,hf,?_⟩
  intro i hi a
  let g := (f i).comp ((Y.G.co 2).f.comp (cellIn Y.G a))
  have eq (v : OpenDisk 2) : g (diskSphere 2 (interiorInclusion 2 v)) =
      ComplexProjectiveSpec.stage (n i) (Y.chart (interiorMap Y.X.X 2 a v) i) := by
    change f i ((Y.G.co 2).f (cellIn Y.G a _)) = _
    rw [cellInDisk]
    change f i ((Y.G.co 2).f ((Y.G.L 2).atPt _)) = _
    rw [Y.G.cf,hq]
    rfl
  constructor
  · exact fun e => onBottom_of_cell (X := Y.X) M a _ g eq ((h i hi a).1 e)
  · intro e
    apply BasedMap.ext
    intro z
    by_cases hz : z = (sph 2).val.point
    · subst z
      exact g.point_eq
    obtain ⟨v,rfl⟩ := disk_rep (p := 2) z hz
    exact (eq v).trans ((h i hi a).2 e _ ⟨v,rfl⟩)

open private range_iff stageEmbedding from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProjectiveCellCharts

lemma pivot_zero (M : ProjectiveModel) (w : LineSpaces.Infinite ℂ) :
    Pivot w 0 ↔ w = (infiniteCW M).val.point := by
  constructor
  · rintro ⟨a,ha,e⟩
    apply bottom_line M
    exact (ha 1).trans (by simp [Finset.filter_singleton,e])
  · intro e
    obtain ⟨a,ha,_⟩ := unique_pivots w
    have ew : w.space = flag ℂ 1 := by
      rw [e]
      exact M.infinity.trans flag_one.symm
    have h := (bounded_iff ha 1).mpr ew.le 0
    exact ⟨a,ha,by omega⟩

lemma pivot_one (M : ProjectiveModel) (w : LineSpaces.Infinite ℂ) :
    Pivot w 1 ↔ w ∈ Set.range (ComplexProjectiveSpec.stage 1) \ {(infiniteCW M).val.point} := by
  constructor
  · intro h
    refine ⟨(range_iff h 1).mpr le_rfl,?_⟩
    intro e
    have hz := (pivot_zero M w).mpr e
    exact absurd ((range_iff h 0).mp ((range_iff hz 0).mpr le_rfl)) (by decide)
  · rintro ⟨he,hn⟩
    obtain ⟨a,ha,_⟩ := unique_pivots w
    have h := (range_iff (w := w) (k := a 0) ⟨a,ha,rfl⟩ 1).mp he
    have nz : a 0 ≠ 0 := fun e => hn ((pivot_zero M w).mp ⟨a,ha,e⟩)
    exact ⟨a,ha,by omega⟩

lemma classified_layer (I : CellIndex n Y.X) (h : Classified Y.chart I)
    (p : ℕ) (a : Cell Y.X.X p) (z : Y.X.X) :
    z ∈ openCell Y.X.X p a ↔ ∀ i, Pivot
      (ComplexProjectiveSpec.stage (n i) (Y.chart z i)) ((I.layer p a).val i) := by
  have he := h (I.layer p a).val z
  have eq : I.cells (I.layer p a).val = ⟨p,a⟩ := I.cells.apply_symm_apply _
  rw [eq] at he
  exact he

lemma weight_two {a : Exp r} (h : weight a = 2) (i : Fin r) (hi : a i ≠ 0) :
    a = variableExp i := by
  have hsum : ∑ j, a j = 1 := by
    unfold weight at h
    rw [← Nat.cast_sum] at h
    omega
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) a (Finset.mem_univ i)
  funext j
  by_cases e : j = i
  · subst j
    simp [variableExp]
    omega
  · have hl := Finset.single_le_sum (s := Finset.univ.erase i) (f := a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ j⟩)
    simp [variableExp,Pi.single_apply,e]
    omega

lemma open_axes (M : ProjectiveModel) (Y : Stage n) (I : CellIndex n Y.X)
    (h : Classified Y.chart I) : OpenAxes M Y I := by
  intro i hi a
  have hc := classified_layer (Y := Y) I h 2 a
  constructor
  · intro ha
    have ei : ((I.layer 2 a).val i).val = 1 := by
      simpa [variableExp,powers] using congrFun ha i
    have ej (j : Fin r) (hj : j ≠ i) : ((I.layer 2 a).val j).val = 0 := by
      simpa [variableExp,powers,Pi.single_apply,hj] using congrFun ha j
    refine ⟨?_,?_,?_⟩
    · intro z hz
      apply (pivot_one M _).mp
      have he := (hc z).mp hz i
      rw [ei] at he
      exact he
    · intro z hz w hw e
      apply Y.chart.injective
      funext j
      apply (stageEmbedding (n j)).injective
      by_cases hj : j = i
      · subst j
        exact e
      have eq (y) (hy : y ∈ openCell Y.X.X 2 a) :
          ComplexProjectiveSpec.stage (n j) (Y.chart y j) = (infiniteCW M).val.point :=
        (pivot_zero M _).mp (by rw [← ej j hj]; exact (hc y).mp hy j)
      exact (eq z hz).trans (eq w hw).symm
    · intro w hw
      have hv := (pivot_one M w).mpr hw
      have hi' : 1 ≤ n i := by simpa [variableExp] using hi i
      obtain ⟨v,rfl⟩ := (range_iff hv (n i)).mpr hi'
      let z := interiorMap Y.X.X 2 a ⟨0,by simp⟩
      have hz : z ∈ openCell Y.X.X 2 a := ⟨_,rfl⟩
      refine ⟨Y.chart.symm (Function.update (Y.chart z) i v),?_,?_⟩
      · apply (hc _).mpr
        intro j
        rw [Y.chart.apply_symm_apply]
        by_cases hj : j = i
        · subst j
          rw [Function.update_self,ei]
          exact hv
        · rw [Function.update_of_ne hj]
          exact (hc z).mp hz j
      · simp
  · intro ha z hz
    have ei : powers (I.layer 2 a).val i = 0 := by
      by_contra e
      exact ha (weight_two (I.layer 2 a).property i e)
    apply (pivot_zero M _).mp
    rw [← ei]
    exact (hc z).mp hz i

lemma axes_exist (M : ProjectiveModel) (n : Exp r) (hr : 1 ≤ r) :
    ∃ (X : FinCW.{0}) (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X)
      (f : Fin r → BasedMap ((geometry X).Q 2).obj.val (infiniteCW M).val),
      Classified e I ∧
      (∀ i, (f i).comp (AHSS.projection (geometry X) 2) = axisMap M (chartStage n X e) i) ∧
      BottomCells M (chartStage n X e) I f := by
  obtain ⟨X,e,⟨I,hI⟩,he⟩ := finite_model n hr
  let Y := chartStage n X e
  obtain ⟨f,hf,hb⟩ := bottom_of_open M Y I (open_axes M Y I hI) (fun i z hz => he M z hz i)
  exact ⟨X,e,I,f,hI,hf,hb⟩

theorem calculation_of_diagonal
    (h : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 → ∀ (n : Exp r) (X : FinCW.{0})
      (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X),
      Classified e I → ∃ δ : Diagonal X, Symbols.DiagonalEntries (Y := chartStage n X e) I δ) :
    FinitePowersSpec.calculation := by
  apply calculation_of_geometry
  intro M r hr h3 n
  obtain ⟨X,e,I,f,hI,hf,hb⟩ := axes_exist M n hr
  obtain ⟨δ,hd⟩ := h r hr h3 n X e I hI
  exact ⟨X,e,I,δ,f,hf,hb,hd⟩

end TwoCell

namespace Rectangle
open Incidence IncidenceIntegral
open private smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable {X : FinCW.{0}} {G : Geometry X} (C : CellMaps G) {p q : ℕ}

abbrev proj (i : Cell X.X p) (x : X.X) := C.out i (face G p x)

lemma face_disk (i : Cell X.X p) (v : OpenDisk p) :
    face G p (interiorMap X.X p i v) =
      C.ins i (diskSphere p (interiorInclusion p v)) := by
  have h : interiorMap X.X p i v ∈ sk X p := by
    simp only [sk,skeletonLT,Set.mem_iUnion]
    exact ⟨p,by omega,i,v,rfl⟩
  rw [face,dite_eq_left h,C.disk]
  rfl

lemma proj_open (i : Cell X.X p) : Set.BijOn (proj C i) (openCell X.X p i)
    {z | z ≠ (sphStage p).point} := by
  have eq (v : OpenDisk p) : proj C i (interiorMap X.X p i v) =
      diskSphere p (interiorInclusion p v) := by
    rw [proj,face_disk C,C.same]
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    rw [eq]
    exact disk_ne v
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ h
    rw [eq,eq] at h
    have e := congrArg (C.ins i) h
    rw [← face_disk,← face_disk] at e
    unfold face at e
    split at e
    · split at e
      · rcases (G.L p).sep _ _ e with a|a
        · exact congrArg Subtype.val a
        · exact (disk_ne v ((eq v).symm.trans
            ((congrArg (C.out i) (coordBase G p a)).trans (C.out i).point_eq))).elim
      · rename_i hw
        exact (hw (by simp only [sk,skeletonLT,Set.mem_iUnion]; exact ⟨p,by omega,i,w,rfl⟩)).elim
    · rename_i hv
      exact (hv (by simp only [sk,skeletonLT,Set.mem_iUnion]; exact ⟨p,by omega,i,v,rfl⟩)).elim
  · intro z hz
    obtain ⟨v,rfl⟩ := disk_rep (p := p) z hz
    exact ⟨_,⟨v,rfl⟩,eq v⟩

lemma proj_off (i : Cell X.X p) {x : X.X} (h : x ∉ openCell X.X p i) :
    proj C i x = (sphStage p).point := by
  by_cases hx : x ∈ sk X p
  · by_cases hy : x ∈ sk X (p-1)
    · exact (congrArg (C.out i) (coordBase G p hy)).trans (C.out i).point_eq
    simp only [sk,skeletonLT,Set.mem_iUnion] at hx hy
    obtain ⟨k,hk,j,hj⟩ := hx
    have e : k = p := by
      by_contra e
      exact hy ⟨k,by omega,j,hj⟩
    subst k
    have ne : j ≠ i := by rintro rfl; exact h hj
    obtain ⟨v,rfl⟩ := hj
    rw [proj,face_disk C,C.other i j ne]
  rw [proj,face,dite_eq_right hx,(C.out i).point_eq]

def unpair (A B : BasedSpace.{0}) : smash A B → Option (A × B) :=
  Quot.lift (fun z : A × B => if z.1 = A.point ∨ z.2 = B.point then none else some z)
    (fun _ _ h => (if_pos h.1).trans (if_pos h.2).symm)

lemma unpair_eq {A B : BasedSpace.{0}} {x : A} {y : B} (a : x ≠ A.point) (b : y ≠ B.point) :
    unpair A B (smashPoint _ _ x y) = some (x,y) := if_neg (not_or.mpr ⟨a,b⟩)

lemma unpair_base (A B : BasedSpace.{0}) : unpair A B (smash A B).point = none :=
  if_pos (.inl rfl)

variable (δ : Diagonal X) (S : Splitting.{0}) (i : Cell X.X p) (j : Cell X.X q)

def component (z : δ.W.X) := S.inverse p q
  (smashPoint _ _ (proj C i (δ.e z).1) (proj C j (δ.e z).2))

lemma component_off {z : δ.W.X} (hz : z ∉ region δ i j) :
    component C δ S i j z = (sphStage (q+p)).point := by
  unfold component
  by_cases a : (δ.e z).1 ∈ openCell X.X p i
  · rw [smashBase (.inr (proj_off C j (fun b => hz ⟨a,b⟩))),(S.inverse p q).point_eq]
  rw [smashBase (.inl (proj_off C i a)),(S.inverse p q).point_eq]

lemma component_open : Set.BijOn (component C δ S i j) (region δ i j)
    {z | z ≠ (sphStage (q+p)).point} := by
  let A := sphStage.{0} p
  let B := sphStage.{0} q
  have decode (z : δ.W.X) (hz : z ∈ region δ i j) :
      unpair A B (S.cut p q (component C δ S i j z)) =
        some (proj C i (δ.e z).1,proj C j (δ.e z).2) := by
    rw [component,S.right]
    exact unpair_eq ((proj_open C i).mapsTo hz.1) ((proj_open C j).mapsTo hz.2)
  refine ⟨?_,?_,?_⟩
  · intro z hz h
    have e := decode z hz
    rw [h,(S.cut p q).point_eq,unpair_base] at e
    contradiction
  · intro z hz w hw h
    have e := decode z hz
    rw [h,decode w hw] at e
    exact δ.e.injective (Prod.ext ((proj_open C i).injOn hz.1 hw.1
      (congrArg Prod.fst (Option.some.inj e.symm))) ((proj_open C j).injOn hz.2 hw.2
        (congrArg Prod.snd (Option.some.inj e.symm))))
  · intro z hz
    have rep : ∃ (a : A) (b : B), S.cut p q z = smashPoint A B a b := by
      generalize S.cut p q z = t
      induction t using Quot.ind with | _ x => exact ⟨x.1,x.2,rfl⟩
    obtain ⟨a,b,he⟩ := rep
    have ne : ¬ (a = A.point ∨ b = B.point) := by
      intro h
      apply hz
      rw [← S.left p q z,he,smashBase h,(S.inverse p q).point_eq]
    obtain ⟨x,hx,ex⟩ := (proj_open C i).surjOn (show a ≠ A.point from (not_or.mp ne).1)
    obtain ⟨y,hy,ey⟩ := (proj_open C j).surjOn (show b ≠ B.point from (not_or.mp ne).2)
    refine ⟨δ.e.symm (x,y),?_,?_⟩
    · change (_ ∈ _ ∧ _ ∈ _)
      rw [δ.e.apply_symm_apply]
      exact ⟨hx,hy⟩
    · unfold component
      rw [δ.e.apply_symm_apply]
      exact (congrArg (S.inverse p q) (by rw [he,← ex,← ey] : smashPoint _ _ (proj C i x)
        (proj C j y) = S.cut p q z)).trans (S.left p q z)

lemma ins_proj (i : Cell X.X p) {x : X.X} (hx : x ∈ openCell X.X p i) :
    C.ins i (proj C i x) = face G p x := by
  obtain ⟨v,rfl⟩ := hx
  rw [proj,face_disk C,C.same]

lemma sphere_bij {A B : BasedSpace.{0}} (f : BasedMap A B)
    (h : Set.BijOn f {a | a ≠ A.point} {b | b ≠ B.point}) : Function.Bijective f := by
  constructor
  · intro a b e
    by_cases ha : a = A.point
    · by_cases hb : b = A.point
      · exact ha.trans hb.symm
      exact (h.mapsTo hb (e.symm.trans ((congrArg f ha).trans f.point_eq))).elim
    by_cases hb : b = A.point
    · exact (h.mapsTo ha (e.trans ((congrArg f hb).trans f.point_eq))).elim
    exact h.injOn ha hb e
  · intro b
    by_cases hb : b = B.point
    · exact ⟨_,f.point_eq.trans hb.symm⟩
    obtain ⟨a,_,ha⟩ := h.surjOn hb
    exact ⟨a,ha⟩

lemma proj_bij {W : FinCW.{0}} {K : Geometry W} (B : CellMaps K)
    (k : Cell W.X p) (P : BasedMap (K.L p).obj.val (sphStage p))
    (h : Set.BijOn (fun x => P (face K p x)) (openCell W.X p k) {z | z ≠ (sphStage p).point}) :
    Function.Bijective (P.comp (B.ins k)) := by
  apply sphere_bij
  have eq (x) (hx : x ∈ openCell W.X p k) :
      P.comp (B.ins k) (proj B k x) = P (face K p x) :=
    congrArg P (ins_proj B k hx)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (proj_open B k).surjOn hz
    rw [eq x hx]
    exact h.mapsTo hx
  · intro z hz w hw e
    obtain ⟨x,hx,rfl⟩ := (proj_open B k).surjOn hz
    obtain ⟨y,hy,rfl⟩ := (proj_open B k).surjOn hw
    rw [eq x hx,eq y hy] at e
    exact congrArg (proj B k) (h.injOn hx hy e)
  · intro z hz
    obtain ⟨x,hx,e⟩ := h.surjOn hz
    exact ⟨_,(proj_open B k).mapsTo hx,(eq x hx).trans e⟩

lemma proj_other {W : FinCW.{0}} {K : Geometry W} (B : CellMaps K)
    (k : Cell W.X p) (P : BasedMap (K.L p).obj.val (sphStage p))
    (h : ∀ x ∈ sk W p, x ∉ openCell W.X p k → P (face K p x) = (sphStage p).point)
    (l : Cell W.X p) (ne : l ≠ k) (z : sphStage p) :
    P (B.ins l z) = (sphStage p).point := by
  by_cases hz : z = (sphStage p).point
  · rw [hz,(B.ins l).point_eq,P.point_eq]
  obtain ⟨x,hx,rfl⟩ := (proj_open B l).surjOn hz
  rw [ins_proj B l hx]
  apply h
  · simp only [sk,skeletonLT,Set.mem_iUnion]
    exact ⟨p,by omega,l,hx⟩
  intro hk
  exact ne (Sigma.mk.inj_iff.mp (PageProducts.ProductCW.uniqueCell
    (V := W) (a := ⟨p,l⟩) (b := ⟨p,k⟩) hx hk)).2.eq

open private Rcomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators
open HomologicalComplex
lemma inverse_degree (D : LayerComparison.{0}) (f : EndSphere.{0} p)
    (hf : Function.Bijective f) :
    ∃ (g : EndSphere.{0} p) (u : ℤˣ), (∀ z, g (f z) = z) ∧
      Rmap p g (D.gen p 1) = D.gen p (u : ℤ) := by
  letI : CompactSpace (sph p).val := sphereCompact p
  letI : T2Space (sph p).val := (sphereObj p).2.some.val.hausdorff
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.hom.continuous
  let g := backward (A := sph p) (X := sph p) e f.point_eq
  have eg : g.comp f = .id _ := BasedMap.ext e.symm_apply_apply
  let a := (D.gen p).symm (Rmap p g (D.gen p 1))
  let b := (D.gen p).symm (Rmap p f (D.gen p 1))
  have hb : Rmap p f (D.gen p 1) = b • D.gen p 1 := by
    apply (D.gen p).symm.injective
    rw [map_zsmul,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id,mul_one]
  have eq : Rmap p g (Rmap p f (D.gen p 1)) = D.gen p 1 := by
    rw [Rcomp,eg]
    unfold Rmap
    rw [pushId,homologyMap_id]
    rfl
  rw [hb,map_zsmul] at eq
  have ba : b*a = 1 := by
    have v := congrArg (D.gen p).symm eq
    rw [map_zsmul,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id] at v
    exact v
  exact ⟨g,⟨a,b,(mul_comm _ _).trans ba,ba⟩,e.symm_apply_apply,
    ((D.gen p).apply_symm_apply _).symm⟩

open P202Specs.CellularChains

def coefficient {W : FinCW.{0}} (f : CellularMap X.X W.X) (a : Cell X.X p) (b : Cell W.X p) : ℤ :=
  ProjectiveDiagonalMatrix.matrix X W f p (Finsupp.single a 1) b

lemma read_degree {W : FinCW.{0}} {K : Geometry W} {f : CellularMap X.X W.X}
    (m : Induced G K f) (k : Cell W.X p) (P : BasedMap (K.L p).obj.val (sphStage p))
    (h : Set.BijOn (fun x => P (face K p x)) (openCell W.X p k) {z | z ≠ (sphStage p).point})
    (ho : ∀ x ∈ sk W p, x ∉ openCell W.X p k → P (face K p x) = (sphStage p).point) :
    ∃ u : ℤˣ, ∀ (a : Cell X.X p) (d : ℤ),
      (∀ x, Rmap p ((P.comp (m.l p)).comp (C.ins a)) x = d • x) →
      coefficient (X := X) (W := W) f a k = d * (u : ℤ) := by
  obtain ⟨D⟩ := layerComparison.{0}
  let B := cellMaps K
  obtain ⟨g,u,hg,hu⟩ := inverse_degree D _ (proj_bij B k P h)
  have other (l) (ne : l ≠ k) (z) : (g.comp P) (B.ins l z) = (sphStage p).point :=
    (congrArg g (proj_other B k P ho l ne z)).trans g.point_eq
  refine ⟨u,fun a d hd => ?_⟩
  have eq : Rmap p ((g.comp P).comp ((m.l p).comp (C.ins a))) (D.gen p 1) =
      d • D.gen p (u : ℤ) := by
    rw [← hu,← map_zsmul,← hd,Rcomp]
    rfl
  rw [← Rcomp p _ (g.comp P),← Rcomp p (C.ins a),← D.inclusion G p a (C.ins a) (C.disk a),← D.natural m p,
    D.projection K p B.ins k (g.comp P) B.disk hg other] at eq
  have v := congrArg (D.gen p).symm eq
  rw [map_zsmul,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id] at v
  exact v

lemma entry_coefficient (R : RingData E M.zeroCW) (B : CellMaps (geometry X))
    (k : Cell δ.W.X (q+p)) (hk : openCell δ.W.X (q+p) k = region δ i j) :
    ∃ u : ℤˣ, ∀ (a : Cell X.X (q+p)) (d : ℤ), Entry B δ S i j a d →
      coefficient (X := X) (W := δ.W) δ.f a k = d * (u : ℤ) := by
  let s : ℤ := ↑(q+p : ℕ)
  have hs : s = (p : ℤ)+q := by unfold s; omega
  obtain ⟨f,hf,_⟩ := productTest R geometry δ.filt hs
  let P := (S.inverse p q).comp ((pairMaps (B.out i) (B.out j) (pairContinuous p q)).comp f)
  have e (z : sk δ.W s) : P (((geometry δ.W).L s).atPt z) = component B δ S i j z.val := by
    change S.inverse p q (pairMaps (B.out i) (B.out j) (pairContinuous p q) (f (((geometry δ.W).L s).atPt z))) = _
    rw [hf]
    rfl
  have e' (x : δ.W.X) (hx : x ∈ sk δ.W s) :
      P (face (geometry δ.W) s x) = component B δ S i j x := by
    rw [face,dite_eq_left hx]
    exact e ⟨x,hx⟩
  have bij : Set.BijOn (fun x => P (face (geometry δ.W) s x)) (openCell δ.W.X (q+p) k)
      {z | z ≠ (sphStage (q+p)).point} := by
    have h := component_open B δ S i j
    rw [← hk] at h
    apply h.congr
    intro x hx
    exact (e' x (by unfold s; simp only [sk,skeletonLT,Set.mem_iUnion]
                    exact ⟨q+p,by omega,k,hx⟩)).symm
  obtain ⟨u,hu⟩ := read_degree B (diagMap geometry δ) k P bij (fun x hx hn =>
    (e' x hx).trans (component_off B δ S i j (by rwa [← hk])))
  refine ⟨u,?_⟩
  rintro a d ⟨F,hF,hd⟩
  have ef : F = P.comp ((diagMap geometry δ).l s) := by
    apply BasedMap.ext
    apply onPiece ((geometry X).L s)
    intro z
    change F (((geometry X).L s).atPt z) = P ((diagMap geometry δ).l s (((geometry X).L s).atPt z))
    erw [hF,(diagMap geometry δ).eqL,e]
    rfl
  exact hu a d (ef ▸ hd)

def Rectangular (δ : Diagonal X) : Prop :=
  (∀ p q (i : Cell X.X p) (j : Cell X.X q),
    ∃ k : Cell δ.W.X (q+p), openCell δ.W.X (q+p) k = region δ i j) ∧
  Rectangles δ

lemma rectangular_diagonal (X : FinCW.{0}) : ∃ δ : Diagonal X, Rectangular δ := by
  obtain ⟨@⟨A,a,b,c,d,e,f,g,h⟩,eq⟩ := PageProducts.ProductCW.existsCW X X
  change A = PageProducts.ProductCW.cells X X at eq
  subst A
  let C := @CWStructure.mk _ _ (PageProducts.ProductCW.cells X X) a b c d e f g h
  let W : FinCW.{0} := @FinCW.mk (X.X × X.X) _ C (PageProducts.ProductCW.finite X X)
  let map : C(X.X,W.X) := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
  obtain ⟨F,hF,⟨H⟩⟩ := Cellular.relativeCellular (Ordinary.CW.bot X.X) map
    (fun _ _ h => (Ordinary.CW.noCell h.1).elim)
  have skel : ∀ n, Set.MapsTo F (skeletonLT X.X n) (skeletonLT W.X n) := by
    rintro (_|n)
    · simp [skeletonLT]
    · rw [skeletonSucc X,skeletonSucc W]
      exact hF n
  let δ : Diagonal X := ⟨W,Homeomorph.refl _,PageProducts.ProductCW.stages X X,⟨F,skel⟩,
    ⟨H.toHomotopy.symm⟩⟩
  refine ⟨δ,?_,?_⟩
  · intro p q i j
    let k : Rect X X (q+p) := ⟨(⟨p,i⟩,⟨q,j⟩),Nat.add_comm q p⟩
    exact ⟨k,PageProducts.ProductCW.rectangle X X _ k⟩
  · intro s k
    change Rect X X s at k
    exact ⟨_,_,k.val.1.2,k.val.2.2,k.property,PageProducts.ProductCW.rectangle X X _ k⟩

def MatrixLaw (I : CellIndex n X) (δ : Diagonal X) : Prop :=
  ∀ (p : ℕ) (i : Cell X.X 2) (j : Cell X.X p) (b : Cell δ.W.X (p+2)),
    openCell δ.W.X (p+2) b = region δ i j →
    let a := powers (I.layer 2 i).val + powers (I.layer p j).val
    a ≤ n → ∃ u : ℤˣ, ∀ k : Cell X.X (p+2),
      coefficient (X := X) (W := δ.W) δ.f k b =
        if powers (I.layer (p+2) k).val = a then (u : ℤ) else 0

lemma entries (R : RingData E M.zeroCW)
    (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X)
    (h : Rectangular δ) (m : MatrixLaw I δ) :
    Symbols.DiagonalEntries (Y := chartStage n X e) I δ := by
  intro B p i j a ha
  obtain ⟨k,hk⟩ := h.1 2 p i j
  obtain ⟨v,hv⟩ := m p i j k hk ha
  obtain ⟨u,hu⟩ := entry_coefficient (M := M) δ splitting i j R B k hk
  refine ⟨v*u⁻¹,?_⟩
  intro z d hd
  have eq := (hu z d hd).symm.trans (hv z)
  change d * (u : ℤ) = if powers (I.layer (p+2) z).val = a then (v : ℤ) else 0 at eq
  rw [← mul_one d,← Units.mul_inv u,← mul_assoc,eq,Units.val_mul,ite_mul,zero_mul]

end Rectangle

theorem calculation_of_matrix
    (law : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 → ∀ (n : Exp r) (X : FinCW.{0})
      (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))) (I : CellIndex n X),
      Classified e I → ∀ δ : Diagonal X, Rectangle.Rectangular δ → Rectangle.MatrixLaw I δ) :
    FinitePowersSpec.calculation := by
  apply calculation_of_ring_geometry
  intro M E R r hr h3 n
  obtain ⟨X,e,I,f,hI,hf,hb⟩ := axes_exist M n hr
  obtain ⟨δ,hδ⟩ := Rectangle.rectangular_diagonal X
  exact ⟨X,e,I,δ,f,hf,hb,Rectangle.entries (M := M) δ R e I hδ (law r hr h3 n X e I hI δ hδ)⟩

namespace Integral
open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.CellularChains
open P202Specs.CupProduct P202Specs.UniversalCoefficientsCohomology
open P202.Homology
variable {X W : FinCW.{0}} {s : ℕ}

open ProjectiveDiagonalMatrix (EvenCells Coh Vec matrix)

abbrev chain (X : FinCW.{0}) := cellularComplex X.X ℤ ℤ

lemma no_chains (h : EvenCells X) (p : ℕ) (hp : (p:ℤ) % 2 ≠ 0) :
    Subsingleton ((chain X).X p) := by
  refine ⟨fun a b => (Chains.cellCoordinates X.X p).injective ?_⟩
  exact Finsupp.ext (fun i => (hp (h p i)).elim)

lemma zero_d (h : EvenCells X) (s t : ℕ) : (chain X).d s t = 0 := by
  by_cases rel : (ComplexShape.down ℕ).Rel s t
  · change t+1 = s at rel
    by_cases hs : (s:ℤ) % 2 = 0
    · haveI := no_chains h t (by omega)
      ext x; exact Subsingleton.elim _ _
    haveI := no_chains h s hs
    ext x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  exact (chain X).shape s t rel

def atCycles (h : EvenCells X) (s : ℕ) :=
  (chain X).iCyclesIso s _ rfl (zero_d h _ _)

def atHomology (h : EvenCells X) (s : ℕ) :=
  (chain X).isoHomologyπ _ s rfl (zero_d h _ _)

def cellIso (h : EvenCells X) (s : ℕ) : (chain X).X s ≅ (chain X).homology s :=
  (atCycles h s).symm ≪≫ atHomology h s

lemma cellIso_nat (h : EvenCells X) (k : EvenCells W) (f : CellularMap X.X W.X) (s : ℕ) :
    cellularDegreeMap ℤ ℤ f s ≫ (cellIso k s).hom =
      (cellIso h s).hom ≫ homologyMap (cellularChainMap ℤ ℤ f) s := by
  let F : chain X ⟶ chain W := cellularChainMap ℤ ℤ f
  have e : F.f s ≫ (atCycles k s).inv = (atCycles h s).inv ≫ cyclesMap F s := by
    rw [← cancel_mono (atCycles k s).hom,Category.assoc,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
    change F.f s = _ ≫ cyclesMap F s ≫ (chain W).iCycles s
    rw [cyclesMap_i,← Category.assoc]
    exact ((congrArg (fun a => a ≫ F.f s) (atCycles h s).inv_hom_id).trans
      (Category.id_comp _)).symm
  change F.f s ≫ (atCycles k s).inv ≫ (chain W).homologyπ s =
    ((atCycles h s).inv ≫ (chain X).homologyπ s) ≫ homologyMap F s
  rw [Category.assoc,homologyπ_naturality,← Category.assoc,e,Category.assoc]

abbrev sing (X : FinCW.{0}) (s : ℕ) := homology ℤ ℤ (TopCat.of X.X) (s : ℤ)

def comparison (h : EvenCells X) (s : ℕ) : (chain X).X s ≅ sing X s :=
  cellIso h s ≪≫ (CellularComparison.comparison.{0,0,0} ℤ ℤ).choose X.X s

lemma compare_nat (h : EvenCells X) (k : EvenCells W) (f : CellularMap X.X W.X) (s : ℕ) :
    cellularDegreeMap ℤ ℤ f s ≫ (comparison k s).hom =
      (comparison h s).hom ≫ (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f.map) := by
  have e := (CellularComparison.comparison.{0,0,0} ℤ ℤ).choose_spec.1 X.X W.X f
    (cellularChainMap ℤ ℤ f) (fun _ => rfl) s
  unfold comparison
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,cellIso_nat h k f,
    Category.assoc,e,Category.assoc]

def frame (h : EvenCells X) (s : ℕ) : Vec X s ≃ₗ[ℤ] sing X s :=
  (Chains.cellCoordinates X.X s).symm.trans (comparison h s).toLinearEquiv

def ev (h : EvenCells X) (s : ℕ) : Coh X s →ₗ[ℤ] (Vec X s →ₗ[ℤ] ℤ) :=
  (LinearMap.lcomp ℤ ℤ (frame h s).toLinearMap).comp
    (evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (TopCat.of X.X)) (s : ℤ))

lemma ev_onto (h : EvenCells X) (s : ℕ) : Function.Surjective (ev h s) := by
  obtain ⟨_,_,_,_,hs,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1
    (TopCat.of X.X) s
  intro l
  obtain ⟨a,ha⟩ := hs (l.comp (frame h s).symm.toLinearMap)
  refine ⟨a,?_⟩
  apply LinearMap.ext; intro z
  change evaluation ℤ ℤ _ _ a (frame h s z) = _
  rw [ha]
  exact congrArg l ((frame h s).symm_apply_apply z)

lemma ev_nat (h : EvenCells X) (k : EvenCells W) (f : CellularMap X.X W.X) (s : ℕ)
    (a : Coh W s) (z : Vec X s) :
    ev h s (hPullback ℤ (TopCat.ofHom f.map) s a) z =
      ev k s a (matrix X W f s z) := by
  let m := (ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f.map)
  have e := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ m
    LinearMap.id (s : ℤ) a (frame h s z)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at e
  refine e.trans ?_
  change evaluation ℤ ℤ _ _ a (homologyMap m (s : ℤ) (frame h s z)) =
    evaluation ℤ ℤ _ _ a (frame k s (matrix X W f s z))
  apply congrArg
  let x := (Chains.cellCoordinates X.X s).symm z
  have t := ConcreteCategory.congr_hom (compare_nat h k f s) x
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at t
  refine t.symm.trans ?_
  change (comparison k s).hom (cellularDegreeMap ℤ ℤ f s x) =
    (comparison k s).hom ((Chains.cellCoordinates W.X s).symm
      (Chains.cellCoordinates W.X s (cellularDegreeMap ℤ ℤ f s x)))
  rw [LinearEquiv.symm_apply_apply]

open Rectangle Incidence IncidenceIntegral
open private Rcomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators

lemma matrix_cell (f : CellularMap X.X W.X) (i : Cell X.X s) (j : Cell W.X s)
    (h : Set.BijOn f.map (openCell X.X s i) (openCell W.X s j)) :
    ∃ u : ℤˣ, matrix X W f s (Finsupp.single i 1) =
      Finsupp.single j (u : ℤ) := by
  obtain ⟨D⟩ := layerComparison.{0}
  obtain ⟨m⟩ := induced (geometry X) (geometry W) f
  let A := cellMaps (geometry X)
  let B := cellMaps (geometry W)
  let P := fun k : Cell W.X s => (B.out k).comp (m.l s)
  let F := fun k : Cell W.X s => (P k).comp (A.ins i)
  have eq (k) : Rmap s (F k) (D.gen s 1) =
      D.gen s (matrix X W f s (Finsupp.single i 1) k) := by
    change Rmap s ((B.out k).comp ((m.l s).comp (A.ins i))) _ = _
    rw [← Rcomp,← Rcomp,← D.inclusion _ s i (A.ins i) (A.disk i),← D.natural m s,
      D.projection _ s B.ins k (B.out k) B.disk (B.same k) (B.other k)]
    rfl
  have ep (k) (x) (hx : x ∈ openCell X.X s i) :
      P k (face (geometry X) s x) = proj B k (f.map x) := by
    have hz : x ∈ sk X s := by
      simp only [sk,skeletonLT,Set.mem_iUnion]
      exact ⟨s,by omega,i,hx⟩
    have hw : f.map x ∈ sk W s := f.skeletal _ hz
    change B.out k (m.l s (Multiplicative.face (geometry X) s x)) =
      B.out k (Multiplicative.face (geometry W) s (f.map x))
    simp only [Multiplicative.face,dite_eq_left hz,dite_eq_left hw]
    exact congrArg (B.out k) (m.eqL s ⟨x,hz⟩)
  have bij : Function.Bijective (F j) :=
    proj_bij A i (P j) (((proj_open B j).comp h).congr (fun x hx => (ep j x hx).symm))
  obtain ⟨g,u,hg,hu⟩ := inverse_degree D _ bij
  have e : Rmap s g (Rmap s (F j) (D.gen s 1)) = D.gen s 1 := by
    rw [Rcomp,show g.comp (F j) = .id _ from BasedMap.ext hg]
    unfold Rmap
    rw [pushId,homologyMap_id]
    rfl
  let v := matrix X W f s (Finsupp.single i 1)
  have hv : v j * (u : ℤ) = 1 := by
    rw [eq] at e
    change Rmap s g (D.gen s (v j)) = _ at e
    rw [show v j = v j • (1 : ℤ) by simp,map_zsmul,map_zsmul,hu,← map_zsmul] at e
    simpa [zsmul_eq_mul] using (D.gen s).injective e
  refine ⟨⟨v j,u,hv,(mul_comm _ _).trans hv⟩,?_⟩
  apply Finsupp.ext
  intro k
  by_cases hk : k = j
  · subst k
    rw [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hk]
  have zero : F k = .const _ _ := by
    apply BasedMap.ext
    intro z
    change P k (A.ins i z) = (sphStage s).point
    by_cases hz : z = (sphStage s).point
    · rw [hz,(A.ins i).point_eq,(P k).point_eq]
    obtain ⟨x,hx,rfl⟩ := (proj_open A i).surjOn hz
    rw [ins_proj A i hx,ep k x hx]
    apply proj_off
    intro he
    exact hk (Sigma.mk.inj_iff.mp (PageProducts.ProductCW.uniqueCell
      (V := W) (a := ⟨s,k⟩) (b := ⟨s,j⟩) he (h.mapsTo hx))).2.eq
  apply (D.gen s).injective
  rw [← eq,zero,map_zero]
  unfold Rmap
  rw [Ordinary.push_const,homologyMap_zero]
  rfl


/-- Integral evaluation on cellular chains of even-dimensional CW complexes. -/
def cellularEvaluation : ProjectiveDiagonalMatrix.Evaluation where
  ev := fun _ h => ev h
  onto := fun _ h => ev_onto h
  natural := fun X W h k => ev_nat (X := X) (W := W) h k
  cell := fun X W f s => matrix_cell (X := X) (W := W) (s := s) f

end Integral

/-- Use the same exponent labels in the ordinary diagonal calculation and in
the leading terms of the generalized cohomology classes. -/
lemma chart_of_index {X : FinCW.{0}} (e : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i)))
    (I : CellIndex n X) (h : Classified e I) :
    ∃ A : ProjectiveCellCharts.Chart n X, A.l = fun s i => powers (I.layer s i).val := by
  obtain ⟨A,_,hl⟩ := ProjectiveCellCharts.construct (n := n) (X := X) e
    (fun s i => powers (I.layer s i).val) (fun s i => (I.layer s i).property)
    (classified_layer (Y := chartStage n X e) I h)
  exact ⟨A,hl⟩

lemma projective_models : ProjectiveDiagonalMatrix.Models := by
  intro r hr n
  obtain ⟨X,e,⟨I,hI⟩,_⟩ := finite_model n hr
  obtain ⟨A,_⟩ := chart_of_index e I hI
  exact ⟨X,⟨A⟩⟩

/-- The finite-stage power basis, with its products, filtration and restriction maps. -/
theorem calculation : FinitePowersSpec.calculation := by
  apply calculation_of_matrix
  intro r hr _ n X e I hI δ hδ
  obtain ⟨A,hl⟩ := chart_of_index e I hI
  have law := ProjectiveDiagonalMatrix.matrix_law projective_models
    Integral.cellularEvaluation hr A δ hδ.2
  rw [hl] at law
  exact law

end IndexGeometry.TOP05.FinitePowers
