import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec HomologicalComplex Opposite P202Specs.ChainLES
variable (n k : ℕ) (G : Type) [AddCommGroup G]
lemma short : (dual n k G).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  have h : Both (sequence n k) G := by
    apply Ordinary.bothOfSplit
    intro i
    let hr := Ordinary.pushRetract (step n k 1) (step_inj n k 1) i
    exact ShortComplex.Splitting.ofExactOfRetraction _
      ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ i)) hr.choose hr.choose_spec (by
        change Epi ((HomologicalComplex.eval _ _ i).map (cokernel.π (inclusion n k)))
        infer_instance)
  exact h.2.choose

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open JamesSplittingSpec Product Topology
open JointGeometry.Spectra.Specs
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Shrink
abbrev S := Spaces.sphere 1

structure Squeeze where
  d : C(S,ℝ)
  pos : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = S.point
  f : C(I × S,S)
  start : ∀ x, f (0,x) = x
  close : ∀ t x, d (f (t,x)) ≤ d x
  endpt : ∀ t x, d x ≤ t.val / 4 → f (t,x) = S.point

def distEnd (x : I) : ℝ := min x.val (1-x.val)
def clamp (p : I × I) : I :=
  ⟨max 0 (min 1 ((p.2.val - p.1.val/4)/(1-p.1.val/2))),
    le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma den (t : I) : 0 < 1 - t.val/2 := by linarith [t.property.2]

lemma cont_clamp : Continuous clamp := by
  apply Continuous.subtype_mk
  apply Continuous.max continuous_const
  apply Continuous.min continuous_const
  exact Continuous.div (by fun_prop) (by fun_prop) fun z => (den z.1).ne'

lemma clamp_zero (x : I) : clamp (0,x) = x := by
  apply Subtype.ext
  simp [clamp,min_eq_right x.property.2,max_eq_right x.property.1]

lemma clamp_left (t x : I) (h : x.val ≤ t.val/4) : clamp (t,x) = 0 := by
  apply Subtype.ext
  exact max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (den t).le))

lemma clamp_right (t x : I) (h : 1-x.val ≤ t.val/4) : clamp (t,x) = 1 := by
  apply Subtype.ext
  have e : 1 ≤ (x.val-t.val/4)/(1-t.val/2) := (le_div_iff₀ (den t)).mpr (by linarith)
  simp [clamp,min_eq_left e]

lemma clamp_near (t x : I) : distEnd (clamp (t,x)) ≤ distEnd x := by
  by_cases h : x.val ≤ 1 - x.val
  · rw [distEnd,distEnd,min_eq_left h]
    apply le_trans (min_le_left _ _)
    apply max_le x.property.1
    apply le_trans (min_le_right _ _)
    apply (div_le_iff₀ (den t)).mpr
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h)]
  · rw [distEnd,distEnd,min_eq_right (le_of_not_ge h)]
    apply le_trans (min_le_right _ _)
    apply sub_le_sub_left
    apply le_trans _ (le_max_right _ _)
    apply le_min x.property.2
    apply (le_div_iff₀ (den t)).mpr
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (le_of_not_ge h))]

lemma squeeze_exists : Nonempty Squeeze := by
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison_conditional.{0} 0
  let e := (Homeomorph.funUnique (Fin 1) I).symm
  let p : I → S := q ∘ e
  have hp : IsQuotientMap p := hq.comp e.isQuotientMap
  have he (x : I) : p x = S.point ↔ x = 0 ∨ x = 1 := by
    rw [show p x = S.point ↔ _ from hb (e x)]
    change (∃ _ : Fin 1, x = 0 ∨ x = 1) ↔ _
    simp
  have hd (x : I) : distEnd x = 0 ↔ p x = S.point := by
    rw [he]
    constructor
    · intro hh
      rcases le_total x.val (1-x.val) with h|h
      · exact .inl (Subtype.ext ((min_eq_left h).symm.trans hh))
      · have h' := (min_eq_right h).symm.trans hh
        exact .inr (Subtype.ext (sub_eq_zero.mp h').symm)
    · rintro (rfl|rfl) <;> norm_num [distEnd]
  have ends (t x : I) (h : distEnd x ≤ t.val/4) : p (clamp (t,x)) = S.point :=
    (he _).mpr ((min_le_iff.mp h).imp (clamp_left t x) (clamp_right t x))
  let l := Function.surjInv hp.surjective
  have pl (x : S) : p (l x) = x := Function.surjInv_eq _ _
  have alt (x : I) : l (p x) = x ∨ p x = S.point := by
    exact (hf (e (l (p x))) (e x) (pl _)).imp (fun h => e.injective h) (fun hh => (pl _).symm.trans hh)
  let d := distEnd ∘ l
  have dp (x : I) : d (p x) = distEnd x := by
    rcases alt x with h|h
    · exact congrArg distEnd h
    · exact ((hd _).mpr ((pl _).trans h)).trans ((hd _).mpr h).symm
  let f := fun z : I × S => p (clamp (z.1,l z.2))
  have fp (t x : I) : f (t,p x) = p (clamp (t,x)) := by
    rcases alt x with h|h
    · simp [f,h]
    · have h0 : (0 : ℝ) ≤ t.val/4 := div_nonneg t.property.1 (by norm_num)
      exact (ends t _ (((hd _).mpr ((pl _).trans h)).trans_le h0)).trans
        (ends t x (((hd _).mpr h).trans_le h0)).symm
  have cd : Continuous d := hp.continuous_iff.mpr (by
    change Continuous fun x => d (p x)
    simp_rw [dp]
    unfold distEnd
    fun_prop)
  have cf : Continuous f := by
    apply hp.continuous_lift_prod_right
    simp_rw [fp]
    exact hp.continuous.comp cont_clamp
  refine ⟨⟨⟨d,cd⟩,fun x => le_min (l x).property.1 (sub_nonneg.mpr (l x).property.2),
    fun x => (hd (l x)).trans (by rw [pl]),⟨f,cf⟩,?_,?_,?_⟩⟩
  · intro x
    exact (congrArg p (clamp_zero (l x))).trans (pl _)
  · intro t x
    exact (dp _).trans_le (clamp_near t (l x))
  · intro t x
    exact ends t (l x)

namespace Squeeze
variable (a : Squeeze) {n k : ℕ} [NeZero n]
def level (u : Block n 1) := Finset.univ.inf' Finset.univ_nonempty fun i => a.d (u.2 i)

lemma level_le (u : Block n 1) (i : Fin n) : a.level u ≤ a.d (u.2 i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma attains (u : Block n 1) : ∃ i, a.level u = a.d (u.2 i) := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n))
    (fun i => a.d (u.2 i))
  exact ⟨i,h⟩

lemma level_nn (u : Block n 1) : 0 ≤ a.level u :=
  Finset.le_inf' _ _ fun _ _ => a.pos _

lemma level_cont : Continuous (a.level (n := n)) := by
  apply Continuous.finset_inf'_apply
  exact fun i _ => a.d.continuous.comp ((continuous_apply i).comp continuous_snd)

lemma level_act (perm : Equiv.Perm (Fin n)) (u : Block n 1) : a.level (act perm u) = a.level u := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    obtain ⟨i,rfl⟩ := perm.surjective i
    exact a.level_le (act perm u) i
  · exact Finset.le_inf' _ _ (fun i _ => a.level_le u (perm i))

def radius : Total n 1 → ℝ := Quotient.lift a.level (by
  rintro u _ ⟨perm,rfl⟩
  exact (a.level_act perm u).symm)

lemma radius_cont : Continuous (a.radius (n := n)) :=
  quotient.continuous_iff.mpr a.level_cont

lemma radius_fat (x : Total n 1) : a.radius x = 0 ↔ x ∈ fat n 1 := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  rw [fat_iff]
  change a.level u = 0 ↔ _
  constructor
  · intro h
    obtain ⟨i,hi⟩ := a.attains u
    exact ⟨i,(a.zero _).mp (hi.symm.trans h)⟩
  · rintro ⟨i,hi⟩
    exact le_antisymm ((a.level_le u i).trans_eq ((a.zero _).mpr hi)) (a.level_nn u)

def amount (t : I) (u : Block n 1) : I :=
  ⟨t.val * min 1 (4 * a.level u),
    mul_nonneg t.property.1 (le_min zero_le_one (mul_nonneg (by norm_num) (a.level_nn u))),
    (mul_le_of_le_one_left (le_min zero_le_one (mul_nonneg (by norm_num) (a.level_nn u))) t.property.2).trans (min_le_left _ _)⟩

def retract (t : I) (u : Block n 1) : Block n 1 :=
  (u.1,fun i => a.f (a.amount t u,u.2 i))

lemma retract_cont : Continuous (fun z : I × Block n 1 => a.retract z.1 z.2) := by
  have h : Continuous (fun z : I × Block n 1 => a.amount z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min (continuous_const.mul (a.level_cont.comp continuous_snd)))).subtype_mk _
  exact continuous_snd.fst.prodMk (continuous_pi fun i =>
    a.f.continuous.comp (h.prodMk ((continuous_apply i).comp continuous_snd.snd)))

def deform (t : I) : Total n 1 → Total n 1 := Quotient.lift (π ∘ a.retract t) (by
  rintro u _ ⟨perm,rfl⟩
  have eq : a.amount t (act perm u) = a.amount t u := by simp [amount,a.level_act]
  apply fiber.mpr
  refine ⟨perm,?_⟩
  unfold retract
  rw [eq]
  rfl)

lemma deform_cont : Continuous fun z : I × Total n 1 => a.deform z.1 z.2 := by
  apply quotient.continuous_lift_prod_right
  exact quotient.continuous.comp a.retract_cont

lemma preserves (t : I) {x : Total n 1} (hx : x ∈ U n k 1) : a.deform t x ∈ U n k 1 := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  exact (mem_U (u := a.retract t u)).mpr ((mem_U (u := u)).mp hx)

lemma deform_zero (x : Total n 1) : a.deform 0 x = x := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  have e : a.amount 0 u = 0 := Subtype.ext (zero_mul _)
  exact congrArg π (show a.retract 0 u = u by simp [retract,e,a.start])

lemma deform_fix (t : I) (x : Total n 1) (hx : a.radius x = 0) : a.deform t x = x := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  change a.level u = 0 at hx
  have e : a.amount t u = 0 := by ext; simp [amount,hx]
  exact congrArg π (show a.retract t u = u by simp [retract,e,a.start])

lemma deform_le (t : I) (x : Total n 1) : a.radius (a.deform t x) ≤ a.radius x := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  obtain ⟨i,hi⟩ := a.attains u
  exact (a.level_le (a.retract t u) i).trans ((a.close _ _).trans_eq hi.symm)

lemma deform_one (x : Total n 1) (hx : a.radius x < 1/4) : a.radius (a.deform 1 x) = 0 := by
  obtain ⟨u,rfl⟩ := quotient.surjective x
  change a.level u < 1/4 at hx
  obtain ⟨i,hi⟩ := a.attains u
  apply (a.radius_fat _).mpr
  apply (fat_iff (a.retract 1 u)).mpr
  refine ⟨i,a.endpt (a.amount 1 u) (u.2 i) ?_⟩
  simp only [amount,show (1 : I).val = (1 : ℝ) by rfl,one_mul,min_eq_right (show 4*a.level u ≤ 1 by linarith)]
  linarith

open P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient

def size (n k : ℕ) [NeZero n] : Aug n k 1 → ℝ :=
  Sum.elim (a.radius ∘ Subtype.val) (fun _ => 0)

lemma size_cont (n k : ℕ) [NeZero n] : Continuous (a.size n k) :=
  (a.radius_cont.comp continuous_subtype_val).sumElim continuous_const

lemma size_zero (x : Aug n k 1) : a.size n k x = 0 ↔ x ∈ (pair n k).subspace := by
  cases x with
  | inl y => exact a.radius_fat y.val
  | inr _ => exact iff_of_true rfl rfl

def motion (t : I) : Aug n k 1 → Aug n k 1 :=
  Sum.map (fun x => ⟨a.deform t x.val,a.preserves t x.property⟩) id

lemma motion_cont : Continuous fun z : I × Aug n k 1 => a.motion z.1 z.2 := by
  apply (Homeomorph.prodSumDistrib (X := I) (Y := U n k 1)
    (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  exact ⟨continuous_inl.comp ((a.deform_cont.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _),continuous_inr.comp continuous_snd⟩

lemma motion_le (t : I) (x : Aug n k 1) : a.size n k (a.motion t x) ≤ a.size n k x := by
  cases x with
  | inl y => exact a.deform_le t y.val
  | inr _ => exact le_rfl

def data (n k : ℕ) [NeZero n] : Data.{0} where
  pair := pair n k
  nonempty := ⟨.inr (),rfl⟩
  closed := by
    have e : (pair n k).subspace = {x : Aug n k 1 | a.size n k x = 0} :=
      Set.ext fun x => (a.size_zero x).symm
    rw [e]
    exact isClosed_eq (a.size_cont n k) continuous_const
  neighborhood := {x : Aug n k 1 | a.size n k x < 1/4}
  open_neighborhood := isOpen_lt (a.size_cont n k) continuous_const
  subset_neighborhood := fun x hx => ((a.size_zero x).mpr hx).trans_lt (by norm_num)
  deformation := ⟨fun z => ⟨a.motion z.1 z.2.val,
    (a.motion_le _ _).trans_lt z.2.property⟩,
    (a.motion_cont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  at_zero := by
    rintro ⟨x,hx⟩
    apply Subtype.ext
    change a.motion 0 x = x
    cases x with
    | inl y => exact congrArg Sum.inl (Subtype.ext (a.deform_zero y.val))
    | inr _ => rfl
  at_one := by
    rintro ⟨x,hx⟩
    apply (a.size_zero _).mp
    cases x with
    | inl y => exact a.deform_one y.val hx
    | inr _ => rfl
  fixes := by
    rintro t ⟨x,hx⟩ h
    apply Subtype.ext
    change a.motion t x = x
    cases x with
    | inl y => exact congrArg Sum.inl (Subtype.ext (a.deform_fix t y.val
        ((a.radius_fat y.val).mpr h)))
    | inr _ => rfl

open CategoryTheory OrdinarySpec
omit [NeZero n] in
lemma value_iff (x y : Aug n k 1) :
    value n k 1 x = value n k 1 y ↔ (collapseSetoid (pair n k)).r x y := by
  change _ ↔ x = y ∨ (value n k 1 x = project n 1 (.inr ()) ∧
    value n k 1 y = project n 1 (.inr ()))
  constructor
  · intro e
    cases x with
    | inr _ => exact .inr ⟨rfl,e.symm⟩
    | inl x =>
      cases y with
      | inr _ => exact .inr ⟨e,rfl⟩
      | inl y =>
        rcases (collapse_eq (x := x.val) (y := y.val)).mp e with h|h
        · exact .inl (congrArg Sum.inl (Subtype.ext h))
        · exact .inr h
  · rintro (rfl|⟨h,h'⟩)
    · rfl
    · exact h.trans h'.symm

omit [NeZero n] in
lemma factor (n k : ℕ) : ∃ e : quotientPair (pair n k) ≅ pointedPair (piece n k 1),
    quotientPairMap (pair n k) ≫ e.hom = projection n k := by
  let P := pair n k
  let q := quotientProjection P
  let a : quotientPair P ⟶ pointedPair (piece n k 1) := by
    refine ⟨TopCat.ofHom ⟨Quotient.lift Relative.mk (fun x y h => mk_eq.mpr ((value_iff x y).mpr h)),
      (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).continuous_iff.mpr
        mk_quotient.continuous⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (projection n k).mapsTo hx
  let b : pointedPair (piece n k 1) ⟶ quotientPair P := by
    refine ⟨TopCat.ofHom ⟨Quotient.lift q (fun x y h =>
      (P202.GoodPairQuotient.quotient_eq_iff P x y).mpr ((value_iff x y).mp h)),
      mk_quotient.continuous_iff.mpr q.hom.continuous⟩,?_⟩
    rintro _ (rfl : _ = (piece n k 1).point)
    exact ⟨.inr (),rfl,rfl⟩
  refine ⟨⟨a,b,?_,?_⟩,PairMap.ext _ _ rfl⟩
  · apply PairMap.ext
    ext z
    obtain ⟨x,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective z
    rfl
  · apply PairMap.ext
    ext z
    obtain ⟨x,rfl⟩ := (mk_quotient (n := n) (k := k) (r := 1)).surjective z
    rfl

lemma projection_iso (n k : ℕ) [NeZero n] (G : Type) [AddCommGroup G] :
    isoOnGroups (relativeMap sing (projection n k)) G := by
  obtain ⟨a⟩ := squeeze_exists
  have h : isoOnGroups (relativeMap sing (quotientPairMap (pair n k))) G :=
    Ordinary.goodQuotient (a.data n k) G
  obtain ⟨e,he⟩ := factor n k
  let F := relativeFunctor sing
  change isoOnGroups (F.map (projection n k)) G
  rw [← he,F.map_comp]
  constructor
  · rw [CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr h.1
  · rw [op_comp,CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_left _ _).mpr h.2

end Squeeze
end Shrink
end IndexGeometry.TOP05.JamesBonds.Charts.Relative
