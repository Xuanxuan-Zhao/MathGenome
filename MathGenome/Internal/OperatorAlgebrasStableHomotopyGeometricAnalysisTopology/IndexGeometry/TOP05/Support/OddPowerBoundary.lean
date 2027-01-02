import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerFaceDiagonal

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.RelativeSingularChains (Pair inclusion projection)
open P202Specs.SingularChains
universe w
namespace IndexGeometry.TOP05.OddBoundary
open ProductSpec OddPowerSpec OddEvaluationSpec OddDiagonalSpec OddDiagonal OddEvaluation
open OddDescentSpec (Functional factor firstPrimitive)
open OrdinarySpec BocksteinSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {p n i : ℕ} {X : TopCat.{w}} {Q : Pair.{w}} {D : Diagonal.{w} p} {P : Powers.{w} p}

lemma absIso (X : TopCat.{w}) : IsIso (projection sing (absPair X)) := by
  have h : inclusion sing (absPair X) = 0 := by
    ext j : 1
    by_cases hj : j < 0
    · exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (absPair X).sub j hj).eq_of_src _ _
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have e : x = 0 := by
      apply (ordinaryNonnegativeIso ℤ ℤ (absPair X).sub m).toLinearEquiv.injective
      let : IsEmpty (Simplex (absPair X).sub m) :=
        ⟨fun s => (simplexEquiv _ _ s default).property⟩
      exact Subsingleton.elim (α := Chains ℤ (absPair X).sub m) _ _
    rw [e,map_zero,map_zero]
  exact Limits.cokernel.π_of_zero h

abbrev coord (X : TopCat.{w}) (n : ℕ) := (ordinaryNonnegativeIso ℤ ℤ X n).inv.hom

lemma coord_inc (Q : Pair.{w}) (n : ℕ) :
    (coord Q.space n).comp ((chainMap ℤ ℤ Q.inclusion).f n).hom =
      ((inclusion sing Q).f (n : ℤ)).hom.comp (coord Q.sub n) := by
  apply LinearMap.ext
  intro z
  change ((chainMap ℤ ℤ Q.inclusion).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv) z =
    ((ordinaryNonnegativeIso ℤ ℤ Q.sub n).inv ≫ (inclusion sing Q).f (n : ℤ)) z
  rw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural]
  rfl

lemma coord_diff (X : TopCat.{w}) (n : ℕ) :
    (coord X n).comp (boundary ℤ ℤ X n) =
      ((sing.obj X).d ((n+1 : ℕ) : ℤ) (n : ℤ)).hom.comp (coord X (n+1)) := by
  apply LinearMap.ext
  intro x
  apply (ordinaryNonnegativeIso ℤ ℤ X n).toLinearEquiv.injective
  change (ordinaryNonnegativeIso ℤ ℤ X n).hom
    ((ordinaryNonnegativeIso ℤ ℤ X n).inv (boundary ℤ ℤ X n x)) =
    (ordinaryNonnegativeIso ℤ ℤ X n).hom _
  rw [Iso.inv_hom_id_apply]
  exact congrArg (fun f => f x) (P202.SingularChains.ordinary_boundary ℤ ℤ X n).symm

def Relation (Q : Pair.{w}) (x : Coh p (absPair Q.sub) n) (y : Coh p Q (n+1)) : Prop :=
  ∃ (a : Z (absPair Q.sub) p n) (b : Z Q p (n+1)) (l : Co Q.space n (ZMod p)),
    rClass _ _ _ a = x ∧ rClass _ _ _ b = y ∧
    pull Q.inclusion l = rVal _ _ n a ∧ d l = rVal _ _ (n+1) b

lemma absolute_rep (X : TopCat.{w}) (x : Coh p (absPair X) n)
    (a : (C (sing.obj X) (ZMod p)).cycles (n : ℤ))
    (ha : Bockstein.cl _ _ _ a = back (projection sing (absPair X)) (ZMod p) n x) :
    ∃ b : Z (absPair X) p n, rClass _ _ _ b = x ∧
      rVal _ _ n b = (valZ _ _ _ a).comp (coord X n) := by
  let π := projection sing (absPair X)
  have : IsIso π := absIso X
  refine ⟨Bockstein.pullZ (inv π) _ _ a,?_,?_⟩
  · change Bockstein.cl _ _ _ (Bockstein.pullZ (inv π) _ _ a) = _
    rw [← Bockstein.pull_cl,ha]
    change (back π (ZMod p) n ≫ back (inv π) (ZMod p) n) x = x
    unfold back
    rw [← homologyMap_comp,← Functor.map_comp,← op_comp,IsIso.inv_hom_id]
    simp
  · change (valZ _ _ _ (Bockstein.pullZ (inv π) _ _ a)).comp (relCoord _ n) = _
    rw [Bockstein.pull_val]
    apply LinearMap.ext
    intro z
    change valZ _ _ _ a ((π ≫ inv π).f (n : ℤ) (coord X n z)) = _
    rw [IsIso.hom_inv_id]
    rfl

lemma relation_of_boundary {x : Coh p (absPair Q.sub) n} {y : Coh p Q (n+1)}
    (h : Boundary Q x y) : Relation Q x y := by
  obtain ⟨a,b,l,ha,hb,hl,hd⟩ := h
  obtain ⟨c,hc,ec⟩ := absolute_rep Q.sub x a ha
  refine ⟨c,b,l.comp (coord Q.space n),hc,hb,?_,?_⟩
  · unfold pull
    rw [ec,LinearMap.comp_assoc,coord_inc,← LinearMap.comp_assoc,hl]
  · unfold ProductSpec.d
    rw [LinearMap.comp_assoc,coord_diff,← LinearMap.comp_assoc,hd]
    rfl

lemma boundary_of_relation {x : Coh p (absPair Q.sub) n} {y : Coh p Q (n+1)}
    (h : Relation Q x y) : Boundary Q x y := by
  obtain ⟨a,b,l,rfl,rfl,hl,hd⟩ := h
  let π := projection sing (absPair Q.sub)
  let m := l.comp (ordinaryNonnegativeIso ℤ ℤ Q.space n).hom.hom
  have em : m.comp (coord Q.space n) = l := by
    apply LinearMap.ext
    intro z
    exact congrArg l (Iso.inv_hom_id_apply (ordinaryNonnegativeIso ℤ ℤ Q.space n) z)
  rw [← em] at hl hd
  refine ⟨Bockstein.pullZ π _ _ a,b,m,(Bockstein.pull_cl π a).symm,rfl,?_,?_⟩
  · rw [Bockstein.pull_val]
    unfold pull at hl
    rw [LinearMap.comp_assoc,coord_inc,← LinearMap.comp_assoc] at hl
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ Q.sub n).symm.toLinearEquiv.surjective z
    exact DFunLike.congr_fun hl u
  · unfold ProductSpec.d at hd
    rw [LinearMap.comp_assoc,coord_diff,← LinearMap.comp_assoc] at hd
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ Q.space (n+1)).symm.toLinearEquiv.surjective z
    exact DFunLike.congr_fun hd u

/-- The cochain calculation needed for connecting homomorphisms. -/
def LiftLaw (D : Diagonal.{w} p) (i n : ℕ) : Prop :=
  ∀ {X Y : TopCat.{w}} (f : Y ⟶ X) (l : Co X n (ZMod p)), pull f (d l) = 0 →
    ∃ m : Co X (deg p i n) (ZMod p),
      pull f m = formula D i (pull f l) ∧
      d m = RelativeLaws.move (show deg p i (n+1) = deg p i n + 1 by unfold deg; omega) (formula D i (d l))

lemma regrade_rep {a b : ℕ} (e : a = b) (x : Z Q p a) :
    ∃ y : Z Q p b, rClass Q _ b y = regrade e (rClass Q _ a x) ∧
      rVal Q _ b y = RelativeLaws.move e (rVal Q _ a x) := by
  subst b
  exact ⟨x,rfl,rfl⟩

lemma preserve_of_lift (h : Realizes D P) (hlift : LiftLaw D i n)
    {x : Coh p (absPair Q.sub) n} {y : Coh p Q (n+1)} (hxy : Boundary Q x y) :
    Boundary Q (P _ i n x) (regrade (by unfold deg; omega) (P Q i (n+1) y)) := by
  obtain ⟨a,b,l,rfl,rfl,ha,hb⟩ := relation_of_boundary hxy
  obtain ⟨u,hu,eu⟩ := h _ i _ a
  obtain ⟨v,hv,ev⟩ := h _ i _ b
  obtain ⟨z,ez,hz⟩ := regrade_rep
    (show deg p i (n+1) = deg p i n + 1 by unfold deg; omega) v
  obtain ⟨m,hm,dm⟩ := hlift Q.inclusion l (by rw [hb]; exact RelativeLaws.vanishing Q b)
  apply boundary_of_relation
  refine ⟨u,z,m,eu,by rw [ez,ev],?_,?_⟩
  · rw [hm,ha,hu]
  · rw [dm,hb,hz,hv]

lemma lift_unstable (D : Diagonal.{w} p) (hn : n+1 < 2*i) : LiftLaw D i n := by
  intro X Y f l _
  refine ⟨0,?_,?_⟩
  · rw [formula,ite_eq_right (by omega)]
    simp [pull]
  · rw [formula,ite_eq_right (by omega)]
    have hzero {j k : ℕ} (e : j=k) :
        RelativeLaws.move e (0 : Co X j (ZMod p)) = 0 := by subst k; rfl
    rw [hzero]
    simp [ProductSpec.d]

lemma move_comp {u v : ℕ} (e : u = v) (a : Co X n (ZMod p)) (k : ℕ) :
    RelativeLaws.move e ((evaluate a).comp (realize (D.D k) X u)) =
      (evaluate a).comp (realize (D.D k) X v) := by subst v; rfl

lemma move_smul {u v : ℕ} (e : u = v) (z : Co X u (ZMod p)) (k : ZMod p) :
    RelativeLaws.move e (k • z) = k • RelativeLaws.move e z := by subst v; rfl

lemma normalization_zero (hp : p.Prime) (ho : Odd p) (h : Realizes D P)
    (x : Coh p Q 0) : regrade (by simp [deg]) (P Q 0 0 x) = (x : Coh p Q 0) := by
  let _ := Fact.mk hp
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) 0 x
  obtain ⟨b,hb,eb⟩ := h Q 0 0 a
  obtain ⟨c,hc,ec⟩ := regrade_rep (show deg p 0 0 = 0 by simp [deg]) b
  rw [← eb,← hc]
  have e : c = a := by
    apply val_inj
    rw [ec,hb,formula,ite_eq_left (by decide), (scalars p hp ho).1 0, one_smul,
      move_comp,show (0-2*0)*(p-1) = 0 by simp,D.initial,realize_start]
    apply on_basis
    intro s
    change evaluate _ (awIter _ (p-1) 0 (gen s)) = _
    rw [aw_zero,evaluate,pureWord,extend_single,List.map_replicate,List.prod_replicate,
      Nat.sub_add_cancel hp.pos,ZMod.pow_card]
    rfl
  rw [e]

lemma scalar_succ (p i n : ℕ) :
    scalar p i (n+1) = scalar p i n * ((-1)^(n*((p-1)/2)+1) *
      (Nat.factorial ((p-1)/2) : ZMod p)) := by
  rw [scalar,scalar,nu_add]
  have h : nu p 1 = (Nat.factorial ((p-1)/2) : ZMod p) := by
    simp [nu]
  rw [h]
  simp only [mul_one,add_mul,one_mul,pow_add]
  ring

lemma first_prepend (a : Co X n (ZMod p)) (c : Cell X) (z : Tensor X) :
    firstPrimitive a (prepend c z) = evalCell a c * evaluate (d a) z := by
  suffices h : (firstPrimitive a).comp (prepend c) = evalCell a c • evaluate (d a) from
    DFunLike.congr_fun h z
  apply on_basis
  intro w
  simp [firstPrimitive,prepend,pureWord]

lemma first_diff (a : Co X n (ZMod p)) {k m : ℕ} (hk : 0 < k) {v : Tensor X}
    (hv : v ∈ piece X k m) : firstPrimitive a (dT X v) = evaluate (d a) v := by
  have hc : d (d a) = 0 := by
    unfold ProductSpec.d
    rw [LinearMap.comp_assoc,P202.SingularChains.boundary_squared,LinearMap.comp_zero]
  refine piece_induction hv (P := fun z => firstPrimitive a (dT X z) = evaluate (d a) z)
    (by simp) ?_ (fun x y hx hy => by simp [hx,hy]) (fun r x hx => by simp [hx])
  rintro (_ | ⟨⟨_ | j,s⟩, l⟩) hl _
  · simp at hl; omega
  · rw [← prepend_pure,d_vertex,first_prepend,eval_d _ hc,mul_zero,prepend_pure]
    simp [evaluate,pureWord,evalCell]
  rw [← prepend_pure,← front_gen,d_front,map_add,map_zsmul,front_gen,first_prepend,
    eval_d _ hc,mul_zero,smul_zero,add_zero,front_gen,prepend_pure]
  by_cases e : j = n
  · subst j
    have h : (firstPrimitive a).comp ((front n).flip (pureWord l)) =
        evaluate (d a) (pureWord l) • a := by
      apply on_basis
      intro t
      change firstPrimitive a (front n (gen t) _) = _
      rw [front_gen,first_prepend]
      simp [evalCell,mul_comm]
    change ((firstPrimitive a).comp ((front n).flip (pureWord l))) _ = _
    rw [h]
    simp [evalCell,evaluate,pureWord,ProductSpec.d,OddDiagonal.bd,gen,mul_comm]
  · have h : (firstPrimitive a).comp ((front j).flip (pureWord l)) = 0 := by
      apply on_basis
      intro t
      change firstPrimitive a (front j (gen t) _) = _
      rw [front_gen,first_prepend]
      simp [evalCell,e]
    change ((firstPrimitive a).comp ((front j).flip (pureWord l))) _ = _
    rw [h]
    simp [evaluate,pureWord,evalCell,e]

lemma first_restrict {Y : TopCat.{w}} (f : Y ⟶ X) (a : Co X n (ZMod p))
    (ha : pull f (d a) = 0) {k m : ℕ} (hk : 1 < k) {v : Tensor Y}
    (hv : v ∈ piece Y k m) : firstPrimitive a (OddDiagonalSpec.push f v) = 0 := by
  refine piece_induction hv (P := fun z => firstPrimitive a (OddDiagonalSpec.push f z) = 0)
    (by simp) ?_ (fun x y hx hy => by simp [hx,hy]) (fun r x hx => by simp [hx])
  rintro (_ | ⟨c,l⟩) hl hd
  · simp at hl; omega
  rw [← prepend_pure,push_prepend,first_prepend,← pair_const (d a) 0,pair_push]
  rw [ha,pair_const]
  cases l with
  | nil => simp at hl; omega
  | cons b l => simp [evaluate,pureWord,evalCell]

/-- At the top power the Alexander–Whitney primitive evaluates one copy of
the lift and `p-1` copies of its coboundary, so its restriction vanishes. -/
lemma lift_top (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (hn : n+1 = 2*i) : LiftLaw D i n := by
  intro X Y f a ha
  let m := deg p i n
  refine ⟨(firstPrimitive a).comp (realize (D.D 0) X m),?_,?_⟩
  · rw [formula,ite_eq_right (by omega)]
    apply on_basis
    intro s
    rw [RelativeLaws.pull_single,LinearMap.comp_apply,realize,extend_single,OddDiagonal.naturality]
    exact first_restrict f a ha hp.one_lt (value_grade (D.graded 0) s)
  · have e : scalar p i (n+1) = 1 := hn.symm ▸ (scalars p hp ho).1 i
    rw [formula,ite_eq_left hn.ge,e,one_smul,move_comp,
      show (n+1-2*i)*(p-1) = 0 by rw [hn,Nat.sub_self,zero_mul]]
    apply on_basis
    intro s
    have hh := value_diff (D.D 0) 0 s
    rw [D.chain,pow_zero,one_smul,show value (0 : Family.{w}) s = 0 by simp [value],
      eq_comm,sub_eq_zero] at hh
    change firstPrimitive a (realize (D.D 0) X m (boundary ℤ ℤ X m (Finsupp.single s 1))) = _
    rw [← hh,first_diff a hp.pos (value_grade (D.graded 0) s)]
    rw [LinearMap.comp_apply,realize,extend_single]

lemma preserve_unstable (hp : p.Prime) (ho : Odd p) (h : Realizes D P)
    (hn : n < 2*i) {x : Coh p (absPair Q.sub) n} {y : Coh p Q (n+1)}
    (hxy : Boundary Q x y) :
    Boundary Q (P _ i n x) (regrade (by unfold deg; omega) (P Q i (n+1) y)) := by
  apply preserve_of_lift h _ hxy
  rcases lt_or_eq_of_le (show n+1 ≤ 2*i from hn) with lt | eq
  · exact lift_unstable D lt
  · exact lift_top hp ho D eq

lemma scalar_cancel (hp : p.Prime) (ho : Odd p) (i n : ℕ) :
    scalar p i (n+1) * factor p n = scalar p i n := by
  let _ := Fact.mk hp
  rw [scalar_succ,factor,mul_assoc,mul_mul_mul_comm,← pow_add,← sq,
    show (n*((p-1)/2)+1)+(n+1)*((p-1)/2) = 2*(n*((p-1)/2))+1+(p-1)/2 by ring,
    pow_add,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,mul_assoc,
    ← ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq ho,ZMod.wilsons_lemma]
  simp

def staircase (D : Diagonal.{w} p) (F : ℕ → Functional X p) (r k m : ℕ) :
    Co X m (ZMod p) :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^(r+j) • (F j).comp (realize (D.D (r+j)) X m)

/-- On each simplex, the resolution differential at stage `j+1` cancels the
tensor boundary at stage `j`. At the initial stage use the chain law for
`r = 0` and cyclic invariance for `r > 0`. -/
lemma staircase_diff (ho : Odd p) (D : Diagonal.{w} p) (a : Co X n (ZMod p))
    (F : ℕ → Functional X p) (r k m : ℕ)
    (h0 : F 0 = factor p n • evaluate a)
    (hs : ∀ j < k, ∀ u (z : Tensor X), z ∈ piece X p u →
      F (j+1) (step p (r+j) (t X) z) = F j (dT X z)) :
    d (staircase D F r k m) =
      ((F k).comp (dT X)).comp (realize (D.D (r+k)) X (m+1)) := by
  apply on_basis
  intro s
  let A (j : ℕ) := F j (dT X (value (D.D (r+j)) s))
  let B (j : ℕ) := F j (value (diff (r+j) (D.D (r+j))) s)
  have hb : B 0 = 0 := by
    simp only [B,add_zero,h0,LinearMap.smul_apply]
    cases r with
    | zero => rw [D.chain]; simp [value]
    | succ r => rw [D.higher,eval_coeff ho a (D.graded _)]; simp
  have hc (j : ℕ) (hj : j < k) : B (j+1) = A j := by
    unfold B A
    rw [← Nat.add_assoc,D.higher]
    change F (j+1) (OddDiagonalSpec.push s.down (step p (r+j) (t _) _)) = _
    rw [OddDiagonal.Cyclic.step_map _ _ _ (t X) _ (push_t s.down)]
    exact hs j hj _ _ (value_grade (D.graded _) s)
  have tel (l : ℕ) (hl : l ≤ k) : ∑ j ∈ Finset.range (l+1), (A j - B j) = A l := by
    induction l with
    | zero => simp [hb]
    | succ l ih => rw [Finset.sum_range_succ,ih (by omega),hc l hl]; abel
  rw [ProductSpec.d,LinearMap.comp_apply,staircase,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,realize,extend_single]
  refine Eq.trans ?_ (tel k le_rfl)
  apply Finset.sum_congr rfl
  intro j _
  unfold A B
  rw [value_diff,map_sub,map_zsmul,sub_sub_cancel]
  rfl

/-- The unnormalized evaluations commute with the coboundary up to the signed
factorial and a relative coboundary. The primitive is the sum of the positive
stages of the staircase. It vanishes if the diagonal stops at the initial stage. -/
lemma raw_comparison (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (k m : ℕ) (a : Co X n (ZMod p)) :
    let r := k*(p-1)
    ∃ z : Co X m (ZMod p),
      d z = (evaluate (d a)).comp (realize (D.D (r+(p-1))) X (m+1)) -
        factor p n • d ((evaluate a).comp (realize (D.D r) X m)) ∧
      (∀ {Y : TopCat.{w}} (f : Y ⟶ X), pull f (d a) = 0 → pull f z = 0) ∧
      ((∀ j : ℕ, j ≠ 0 → D.D (r+j) m = 0) → z = 0) := by
  intro r
  obtain ⟨F,h0,hk,hs,hf⟩ := OddDescent.descent p hp ho n a
  have hr : r % 2 = 0 := by
    obtain ⟨q,hq⟩ := ho
    simp [r,hq,Nat.mul_mod]
  have he : (-1 : ℤ)^r = 1 := by
    rw [← Nat.mod_add_div r 2,hr,zero_add,pow_mul,neg_one_sq,one_pow]
  let A := (evaluate a).comp (realize (D.D r) X m)
  have init : (-1 : ℤ)^(r+0) • (F 0).comp (realize (D.D (r+0)) X m) =
      factor p n • A := by
    rw [add_zero,he,one_smul,h0,LinearMap.smul_comp]
  refine ⟨staircase D F r (p-1) m - factor p n • A,?_,?_,?_⟩
  · have sc := staircase_diff ho D a F r (p-1) m h0 (by
      intro j hj u z hz
      rw [show step p (r+j) (t X) = step p j (t X) by
        unfold step; rw [Nat.add_mod,hr,zero_add,Nat.mod_mod]]
      exact hs j hj u z hz)
    unfold ProductSpec.d at sc ⊢
    rw [LinearMap.sub_comp,LinearMap.smul_comp,sc,hk]
    refine congrArg (· - factor p n • d A) ?_
    apply on_basis
    intro s
    simp only [LinearMap.comp_apply,realize,extend_single]
    exact first_diff a hp.pos (value_grade (D.graded _) s)
  · intro Y f ha
    apply on_basis
    intro s
    rw [RelativeLaws.pull_single,LinearMap.sub_apply,staircase,LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [init,sub_self,LinearMap.zero_apply]
    · intro j hj hj0
      rw [LinearMap.smul_apply,LinearMap.comp_apply,realize,extend_single,OddDiagonal.naturality,
        hf f ha j hj hj0 _ _ (value_grade (D.graded _) s),smul_zero]
  · intro hD
    apply sub_eq_zero.mpr
    unfold staircase
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · exact init
    · intro j _ hj
      apply on_basis
      intro s
      simp only [LinearMap.smul_apply,LinearMap.comp_apply,realize,extend_single,value,
        hD j hj,map_zero,smul_zero,LinearMap.zero_apply]

/-- Correct the power of the lift by the relative primitive, keeping its
restriction fixed. Wilson's identity gives the positive connecting sign. -/
lemma lift_of_descent (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (hi : 2*i ≤ n) : LiftLaw D i n := by
  intro X Y f a ha
  obtain ⟨z,dz,hz,_⟩ := raw_comparison hp ho D (n-2*i) (deg p i n) a
  refine ⟨scalar p i (n+1) • z + formula D i a,?_,?_⟩
  · rw [← formula_pull]
    have e := hz f ha
    unfold pull at e ⊢
    rw [LinearMap.add_comp,LinearMap.smul_comp,e,smul_zero,zero_add]
  · have e : (n+1-2*i)*(p-1) = (n-2*i)*(p-1)+(p-1) := by
      rw [show n+1-2*i = n-2*i+1 by omega,Nat.succ_mul]
    rw [formula,ite_eq_left hi,formula,ite_eq_left (by omega),move_smul,move_comp,e]
    unfold ProductSpec.d at dz ⊢
    rw [LinearMap.add_comp,LinearMap.smul_comp,LinearMap.smul_comp,dz,smul_sub,
      smul_smul,scalar_cancel hp ho,sub_add_cancel]

theorem preservation : OddBoundarySpec.preservation.{w} := by
  intro p hp ho D P h Q i n x y hxy
  rcases lt_or_ge n (2*i) with hn | hn
  · exact preserve_unstable hp ho h hn hxy
  · exact preserve_of_lift h (lift_of_descent hp ho D hn) hxy

def raw (D : Diagonal.{w} p) (a : Co X n (ZMod p)) : Co X n (ZMod p) :=
  (evaluate a).comp (realize (D.D (n*(p-1))) X n)

def Bounded (D : Diagonal.{w} p) : Prop :=
  ∀ n r, n*(p-1) < r → D.D r n = 0

/-- At maximal excess on a bounded diagonal, the comparison is exact on cochains. -/
lemma raw_succ (hp : p.Prime) (ho : Odd p) (hD : Bounded D) (a : Co X n (ZMod p)) :
    raw D (d a) = factor p n • d (raw D a) := by
  obtain ⟨z,dz,_,hv⟩ := raw_comparison hp ho D n n a
  rw [hv (fun j hj => hD n _ (by omega)),show d (0 : Co X n (ZMod p)) = 0 by
    simp [ProductSpec.d]] at dz
  unfold raw
  rw [Nat.succ_mul]
  exact sub_eq_zero.mp dz.symm

def ModelLaw (D : Diagonal.{w} p) : Prop :=
  Bounded D ∧ ∃ c : ℕ → ZMod p, c 0 = 1 ∧
    ∀ n {X : TopCat.{w}} (a : Co X n (ZMod p)), raw D a = c n • a

def Test (p n : ℕ) : Prop :=
  ∃ (X : TopCat.{w}) (a : Co X n (ZMod p)) (s : Simplex X (n+1)), d a (gen s) = 1

/-- The indicator of the zeroth face has coboundary one on the standard simplex. -/
lemma test_exists (p n : ℕ) : Test.{w} p n := by
  classical
  let X := TopCat.of (ULift.{w} (Convexity.StdSimplex ℝ (Fin (n+2))))
  let u : C(Convexity.StdSimplex ℝ (Fin (n+2)), X) := ⟨ULift.up, continuous_uliftUp⟩
  let s := (simplexEquiv X (n+1)).symm u
  let a : Co X n (ZMod p) := OddDiagonalSpec.extend fun t => if t = face 0 s then 1 else 0
  refine ⟨X,a,s,?_⟩
  refine (congrArg a (P202.SingularChains.boundary_single ℤ ℤ X n s 1)).trans ?_
  rw [map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [a]
  intro j _ hj
  have ne : face j s ≠ face 0 s := by
    intro he
    have e := congrArg (fun t => simplexEquiv X n t (Convexity.StdSimplex.single 0)) he
    simp only [P202.SingularChains.simplexEquiv_face,s,Equiv.apply_symm_apply,
      ContinuousMap.comp_apply,P202.SingularChains.faceInclusion_vertex] at e
    have h : j.succAbove 0 = (0 : Fin (n+2)).succAbove 0 :=
      Convexity.StdSimplex.single_injective (R := ℝ) (ULift.up_injective e)
    rw [Fin.succAbove_of_castSucc_lt j 0 (by simpa using Fin.pos_of_ne_zero hj),
      Fin.zero_succAbove] at h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  rw [map_zsmul]
  simp only [a,extend_single,if_neg ne,smul_zero]

lemma normalized_raw (hp : p.Prime) (ho : Odd p) (hD : ModelLaw D) :
    ∀ n {X : TopCat.{w}} (a : Co X n (ZMod p)), scalar p 0 n • raw D a = a := by
  obtain ⟨bd,c,hc,ec⟩ := hD
  have h (n : ℕ) : scalar p 0 n * c n = 1 := by
    induction n with
    | zero => rw [hc,mul_one]; exact (scalars p hp ho).1 0
    | succ n ih =>
      obtain ⟨Y,a,s,ha⟩ := test_exists.{w} p n
      have e := raw_succ hp ho bd a
      rw [ec,ec] at e
      have k := DFunLike.congr_fun e (gen s)
      change c (n+1) * d a (gen s) = factor p n * (c n * d a (gen s)) at k
      rw [ha,mul_one,mul_one] at k
      rw [k,← mul_assoc,scalar_cancel hp ho,ih]
  intro n X a
  rw [ec,smul_smul,h,one_smul]

/-- Transfer the identity from the bounded model to any diagonal by a relative
cochain homotopy. Degree zero was computed directly in `normalization_zero`. -/
lemma normalize_with_model (hp : p.Prime) (ho : Odd p) (h : Realizes D P)
    {B : Diagonal.{w} p} (hB : ∀ n {X : TopCat.{w}} (a : Co X n (ZMod p)),
      scalar p 0 n • raw B a = a) (x : Coh p Q (n+1)) :
    regrade (by simp [deg]) (P Q 0 (n+1) x) = (x : Coh p Q (n+1)) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) (n+1) x
  obtain ⟨b,hb,eb⟩ := h Q 0 (n+1) a
  obtain ⟨c,hc,ec⟩ := regrade_rep (show deg p 0 (n+1) = n+1 by simp [deg]) b
  rw [← eb,← hc,← sub_eq_zero,← map_sub]
  obtain ⟨g,hg,dg⟩ := OddEvaluation.comparison p hp ho D B Q (n+1) ((n+1)*(p-1)) n a
  refine RelativeLaws.relative_primitive Q (c-a) (scalar p 0 (n+1) • g) ?_ ?_
  · unfold pull at *
    rw [LinearMap.smul_comp,hg,smul_zero]
  rw [map_sub,ec,hb,formula,ite_eq_left (by omega),move_smul,move_comp,
    show n+1-2*0 = n+1 by omega]
  unfold ProductSpec.d at dg ⊢
  rw [LinearMap.smul_comp,dg,smul_sub]
  exact congrArg (fun z => scalar p 0 (n+1) • raw D (rVal Q _ (n+1) a) - z)
    (hB (n+1) (rVal Q _ (n+1) a))

theorem normalization : OddBoundarySpec.normalization.{w} := by
  intro p hp ho D P h Q n x
  cases n with
  | zero => exact normalization_zero hp ho h x
  | succ n =>
    obtain ⟨B,hB⟩ := OddFace.existence.{w} p hp ho
    exact normalize_with_model hp ho h (B := B) (normalized_raw hp ho (D := B) hB) x

end IndexGeometry.TOP05.OddBoundary
