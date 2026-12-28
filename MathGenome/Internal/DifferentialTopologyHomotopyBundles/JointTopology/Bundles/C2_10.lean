import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveDualExistence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveLiftPowers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveLiftEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_8
import Batteries.Tactic.OpenPrivate

/-!
# Real and complex projective bundle formulas (TOP06, Theorem 2.10)

The ring presentation follows by monic division once we have the module
basis and naturality of the dual Euler class. To apply Leray–Hirsch on a
base in any universe, we compare the tautological lines in bundle charts
with the finite projective model and transport its Euler class and powers.
-/
set_option linter.style.haveILetI false

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.CupProduct
open scoped DirectSum
namespace JointTopology.ProjectiveFormula
open Bundles.Frames
universe u w

section Algebra
open Polynomial
variable {A B : Type*} [Ring A] [Ring B] {f : A →+* B} {x : B} {r : ℕ}

/-- The evaluation kernel consists exactly of right multiples of the
monic relation. In particular this ideal is two-sided, even when odd
cohomology classes make the coefficient ring noncommutative. -/
theorem presentation_of_basis (basis : Function.Bijective (expand f x r))
    (central : ∀ b, Commute b x) (a : Fin r → A)
    (eq : x ^ r + expand f x r a = 0) : Presentation f x r a := by
  let e := eval₂RingHom' f x (fun c => central (f c))
  have ec : ∀ c, e (C c) = f c := fun c => eval₂_C ..
  have ex : e X = x := eval₂_X ..
  refine ⟨central,e,ec,ex,?_,?_⟩
  · intro y
    obtain ⟨b,rfl⟩ := basis.surjective y
    exact ⟨∑ i, C (b i) * X ^ i.val, by simp only [map_sum,map_mul,map_pow,ec,ex,expand]⟩
  have hr : e (relation r a) = 0 := by
    simpa only [relation,map_add,map_pow,ex,map_sum,map_mul,ec,expand] using
      (show x ^ r + expand f x r a = 0 from eq)
  intro p
  constructor
  · intro hp
    rcases subsingleton_or_nontrivial A with h | h
    · exact ⟨0, Subsingleton.elim _ _⟩
    have hm : Monic (relation r a) := monic_X_pow_add (degree_sum_fin_lt a)
    have hd : degree (relation r a) = r := by
      unfold relation
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt a),
        degree_X_pow]
    let q := p %ₘ relation r a
    have hdiv : q + relation r a * (p /ₘ relation r a) = p := modByMonic_add_div ..
    have hq : e q = 0 := by
      simpa only [map_add,map_mul,hr,zero_mul,add_zero,hp] using congrArg e hdiv
    suffices hz : q = 0 by
      exact ⟨p /ₘ relation r a, by simpa only [hz,zero_add] using hdiv.symm⟩
    by_cases hz : q = 0
    · exact hz
    have lt : degree q < r := hd ▸ degree_modByMonic_lt p hm
    have hn : q.natDegree < r := (natDegree_lt_iff_degree_lt hz).mpr lt
    have rep : q = ∑ i : Fin r, C (q.coeff i.val) * X ^ i.val := by
      rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i)]
      exact q.as_sum_range_C_mul_X_pow' hn
    have coeff : (fun i : Fin r => q.coeff i.val) = (0 : Fin r → A) := by
      apply basis.injective
      rw [rep] at hq
      simpa [expand,map_sum,map_mul,map_pow,ec,ex] using hq
    exact rep.trans (by simp [show ∀ i : Fin r, q.coeff i.val = 0 from fun i => congrFun coeff i])
  · rintro ⟨b,rfl⟩
    rw [map_mul,hr,zero_mul]

/-- Realize the presentation as a ring isomorphism. The ideal is the
least two-sided ideal containing the relation. Constants map by f
and the polynomial variable maps to x. -/
theorem Presentation.quotient {a : Fin r → A} (h : Presentation f x r a) :
    ∃ (I : Ideal (Polynomial A)) (_ : I.IsTwoSided),
      relation r a ∈ I ∧
      (∀ J : Ideal (Polynomial A), J.IsTwoSided → relation r a ∈ J → I ≤ J) ∧
      ∃ e : Polynomial A ⧸ I ≃+* B,
        (∀ c, e (Ideal.Quotient.mk I (C c)) = f c) ∧ e (Ideal.Quotient.mk I X) = x := by
  obtain ⟨_,g,hc,hx,hg,hk⟩ := h
  refine ⟨RingHom.ker g,inferInstance,RingHom.mem_ker.mpr ((hk _).mpr dvd_rfl),?_,
    RingHom.quotientKerEquivOfSurjective hg,hc,hx⟩
  intro J hJ hrel p hp
  obtain ⟨q,rfl⟩ := (hk p).mp (RingHom.mem_ker.mp hp)
  exact Ideal.mul_mem_right q J hrel
end Algebra

variable {K R : Type} [RCLike K] [CommRing R] {X : Type w} [TopologicalSpace X]
  (V : VBundle K X) {d : ℕ}

theorem empty_of_rank_zero (hr : V.rank = 0) : IsEmpty (Projective V) := by
  constructor
  intro p
  have h := Submodule.finrank_le p.line.val
  rw [p.line.property, (VectorBundle.continuousLinearEquivAt K V.F V.E p.base).toLinearEquiv.finrank_eq,
    show Module.finrank K V.F = 0 from hr] at h
  exact Nat.not_succ_le_zero _ h

theorem equation_unique {π : P V ⟶ TopCat.of X} {μ : NaturalCohomologyRing.{0,w} R}
    {v : H R (P V) d} (hb : BasisLaw V π μ v)
    {a b : Coeff V R d} (ha : Equation V π μ v a) (hb' : Equation V π μ v b) : a = b := by
  have h := hb.1 (add_left_cancel (ha.trans hb'.symm))
  funext i
  exact DirectSum.of_injective (β := H R (TopCat.of X)) _ (congrFun h i)

section Grading
variable {S : Type u} [CommRing S] {Y Z : TopCat.{w}}

def part (S : Type u) [CommRing S] (Y : TopCat.{w}) (k : ℕ) :
    HStar S Y →+ HStar S Y :=
  (DirectSum.of _ k).comp (DFinsupp.evalAddMonoidHom k)

theorem part_self {n : ℕ} (a : H S Y n) :
    part S Y n (DirectSum.of _ n a) = DirectSum.of _ n a :=
  congrArg (DirectSum.of (H S Y) n) (DirectSum.of_eq_same n a)

theorem part_other {n k : ℕ} (a : H S Y n) (h : k ≠ n) :
    part S Y k (DirectSum.of _ n a) = 0 := by
  change DirectSum.of _ k ((DirectSum.of (H S Y) n a) k) = 0
  rw [DirectSum.of_eq_of_ne n k a h, map_zero]

theorem power_degree (c : CohomologyRing S Y) (v : H S Y d) (r : ℕ) :
    letI := c.gradedRing
    ∃ b : H S Y (d*r), (DirectSum.of (H S Y) d v)^r = DirectSum.of _ _ b := by
  letI := c.gradedRing
  rw [DirectSum.ofPow]
  generalize GradedMonoid.GMonoid.gnpow r v = z
  have eq : r • d = d*r := by simp [Nat.mul_comm]
  generalize d*r = m at eq ⊢
  subst m
  exact ⟨z,rfl⟩

theorem part_mul (μ : NaturalCohomologyRing.{u,w} S) (π : Y ⟶ Z)
    (k n : ℕ) (v : H S Y n) (a : HStar S Z) :
    letI := (μ.ring Y).gradedRing
    letI := (μ.ring Y).algebra
    letI := (μ.ring Z).gradedRing
    letI := (μ.ring Z).algebra
    part S Y (k+n) (μ.pullback π a * DirectSum.of _ n v) =
      μ.pullback π (part S Z k a) * DirectSum.of _ n v := by
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,map_add,add_mul]
  | of i a =>
    by_cases hi : k = i
    · subst i
      rw [part_self,μ.pullback_homogeneous,DirectSum.of_mul_of,part_self]
    · rw [part_other a hi,map_zero,zero_mul,μ.pullback_homogeneous,
        DirectSum.of_mul_of,part_other _ (by omega)]

/-- Take the component in total degree d times the rank. In column j
this selects the coefficient of degree d times (rank minus j). -/
theorem equation_exists (π : P V ⟶ TopCat.of X) (μ : NaturalCohomologyRing.{0,w} R)
    (v : H R (P V) d) (h : BasisLaw V π μ v) : ∃ a, Equation V π μ v a := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  let x := DirectSum.of (H R (P V)) d v
  obtain ⟨b,hb⟩ := h.2 (-(x ^ V.rank))
  refine ⟨fun j => b j (d*(V.rank-j.val)), ?_⟩
  have he := congrArg (part R (P V) (d*V.rank)) hb
  unfold expand at he
  rw [map_sum,map_neg] at he
  obtain ⟨t,ht⟩ := power_degree (μ.ring (P V)) v V.rank
  change x ^ V.rank = _ at ht
  rw [ht,part_self,← ht] at he
  apply add_eq_zero_iff_neg_eq.mpr
  refine he.symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨c,hc⟩ := power_degree (μ.ring (P V)) v j.val
  rw [hc]
  have eq : d*V.rank = d*(V.rank-j.val) + d*j.val := by
    rw [← Nat.left_distrib, Nat.sub_add_cancel j.isLt.le]
  rw [eq]
  exact part_mul μ π _ _ c (b j)
end Grading

theorem central_class {Y : TopCat.{w}} (c : CohomologyRing R Y)
    (v : H R Y d) (sign : (-1 : R)^d = 1) :
    letI := c.gradedRing
    ∀ b : HStar R Y, Commute b (DirectSum.of _ d v) := by
  letI := c.gradedRing
  intro b
  induction b using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | add _ _ ha hb => exact ha.add_left hb
  | of i a =>
    change _ * _ = _ * _
    rw [DirectSum.of_mul_of,DirectSum.of_mul_of,c.product_eq,c.product_eq]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    have h := c.graded_commutative i d a v
    have hs : ((-1 : ℤ)^(i*d)) • c.product d i v a = c.product d i v a := by
      rw [← Int.cast_smul_eq_zsmul R,Int.cast_pow,Int.cast_neg,Int.cast_one,
        Nat.mul_comm i d,pow_mul,sign,one_pow,one_smul]
    rwa [hs] at h

theorem equation_pullback {π : P V ⟶ TopCat.of X} {μ : NaturalCohomologyRing.{0,w} R}
    {v : H R (P V) d} {a : Coeff V R d} (ha : Equation V π μ v a)
    {Y : Type w} [TopologicalSpace Y] (g : C(Y,X))
    (q : P (V.pullback g) ⟶ TopCat.of Y) (F : P (V.pullback g) ⟶ P V)
    (sq : F ≫ π = q ≫ TopCat.ofHom g) :
    Equation (V.pullback g) q μ (hPullback R F d v)
      (fun j => hPullback R (TopCat.ofHom g) _ (a j)) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (TopCat.of Y)).gradedRing
  letI := (μ.ring (TopCat.of Y)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  letI := (μ.ring (P (V.pullback g))).gradedRing
  letI := (μ.ring (P (V.pullback g))).algebra
  have comm (n : ℕ) (c : H R (TopCat.of X) n) :
      hPullback R F n (hPullback R π n c) =
        hPullback R q n (hPullback R (TopCat.ofHom g) n c) := by
    have h := congrArg (fun f => hPullback R f n c) sq
    simp only [hPullback,op_comp,Functor.map_comp] at h
    exact h
  have h := congrArg (μ.pullback F) ha
  unfold Equation
  simp only [expand,liftCoeff,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_add,map_pow,map_sum,map_mul,map_zero,μ.pullback_homogeneous,comm] at h ⊢
  exact h

set_option maxHeartbeats 350000
section Total
open DirectSum
variable {S : Type u} [CommRing S] {Y Z : TopCat.{w}} {r : ℕ}

private def fibreIndex (j : Fin r) : {i : ℕ × Fin r // i.2 = j} ≃ ℕ where
  toFun i := i.val.1
  invFun p := ⟨(p,j),rfl⟩
  left_inv := by rintro ⟨⟨p,i⟩,h⟩; obtain rfl : i = j := h; rfl
  right_inv _ := rfl

private theorem congr_of {ι : Type} [DecidableEq ι] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
    (e : ∀ i, M i ≃+ N i) (i : ι) (a : M i) :
    congrAddEquiv e (DirectSum.of _ i a) = DirectSum.of _ i (e i a) :=
  DirectSum.map_of (fun i => (e i).toAddMonoidHom) i a

private abbrev Grids (S : Type u) [CommRing S] (Z : TopCat.{w}) (r : ℕ) :=
  ⨁ i : ℕ × Fin r, H S Z i.1

private def columns (S : Type u) [CommRing S] (Z : TopCat.{w}) (r : ℕ) :
    Grids S Z r ≃+ (Fin r → HStar S Z) :=
  (sigmaFiberAddEquiv (β := fun i : ℕ × Fin r => H S Z i.1) Prod.snd).trans
    ((congrAddEquiv (fun j : Fin r =>
      equivCongrLeft (β := fun i : {i : ℕ × Fin r // i.2 = j} => H S Z i.val.1)
        (fibreIndex j))).trans (addEquivProd _))

private theorem columns_of (p : ℕ) (j : Fin r) (a : H S Z p) (l : Fin r) :
    columns S Z r (DirectSum.of _ (p,j) a) l =
      if l = j then DirectSum.of _ p a else 0 := by
  unfold columns
  rw [AddEquiv.trans_apply,sigmaFiberAddEquiv_of,AddEquiv.trans_apply,congr_of]
  split
  · rename_i h
    subst l
    change (DirectSum.of (fun _ : Fin r => HStar S Z) j _) j = _
    rw [of_eq_same]
    exact equivCongrLeft_of (β := fun i : {i : ℕ × Fin r // i.2 = j} => H S Z i.val.1) (fibreIndex j) p a
  · rename_i h
    exact of_eq_of_ne j l _ h

/-- Assemble the degreewise Leray–Hirsch isomorphisms into the module
basis statement on the full graded ring. -/
theorem total_basis (π : Y ⟶ Z) (μ : NaturalCohomologyRing.{u,w} S)
    (v : H S Y d) (b : ∀ j : Fin r, H S Y (d*j.val))
    (powers : letI := (μ.ring Y).gradedRing
              ∀ j : Fin r, (DirectSum.of _ d v)^j.val = DirectSum.of _ _ (b j))
    (lh : ∀ k, ∃ e : DirectSum (BLerayLocal.Index (fun j : Fin r => d*j.val) k)
        (BLerayLocal.Coeff S Z (fun j : Fin r => d*j.val) k) ≃ₗ[S] H S Y k,
      ∀ (p : ℕ) (j : Fin r) (h : p + d*j.val = k) (a : H S Z p),
        e (DirectSum.lof S _ (BLerayLocal.Coeff S Z (fun j : Fin r => d*j.val) k) ⟨(p,j),h⟩ a) =
          h ▸ (μ.ring Y).product p (d*j.val) (hPullback S π p a) (b j)) :
    letI := (μ.ring Y).gradedRing
    letI := (μ.ring Y).algebra
    letI := (μ.ring Z).gradedRing
    letI := (μ.ring Z).algebra
    Function.Bijective (expand (μ.pullback π).toRingHom (DirectSum.of _ d v) r) := by
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  choose e he using lh
  let t : Grids S Z r ≃+ HStar S Y :=
    (sigmaFiberAddEquiv (β := fun i : ℕ × Fin r => H S Z i.1)
      (fun i => i.1 + d*i.2.val)).trans (congrAddEquiv (fun k => (e k).toAddEquiv))
  let f := expand (μ.pullback π).toRingHom (DirectSum.of _ d v) r
  have ht : ∀ a, f (columns S Z r a) = t a := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp [f,expand]
    | add x y hx hy =>
      rw [map_add,map_add,← hx,← hy]
      simp only [f,expand,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    | of i a =>
      obtain ⟨p,j⟩ := i
      unfold f expand t
      rw [AddEquiv.trans_apply,sigmaFiberAddEquiv_of,congr_of,Finset.sum_eq_single j]
      · rw [columns_of,ite_eq_left rfl,powers]
        change μ.pullback π (DirectSum.of _ p a) * _ =
          DirectSum.of _ _ (e (p+d*j.val) (DirectSum.lof S _ (BLerayLocal.Coeff S Z (fun j : Fin r => d*j.val) (p+d*j.val)) ⟨(p,j),rfl⟩ a))
        rw [he,μ.pullback_homogeneous,of_mul_of,(μ.ring Y).product_eq]
      · intro l _ h
        rw [columns_of,ite_eq_right h,map_zero,zero_mul]
      · simp
  have hf : f = fun a => t ((columns S Z r).symm a) := by
    funext a
    rw [← ht,AddEquiv.apply_symm_apply]
  change Function.Bijective f
  rw [hf]
  exact t.bijective.comp (columns S Z r).symm.bijective
end Total

set_option maxHeartbeats 600000
open DiskSpec

/-- Reduce the presentation and coefficient naturality to the module basis
and geometric pullback of the Euler class. -/
theorem formula_of_basis (std : E d → K) (sign : (-1 : R)^d = 1)
    (π : P V ⟶ TopCat.of X) (hp : Projection V π)
    (v : H R (P V) d) (hv : Euler V std v)
    (basis : ∀ μ : NaturalCohomologyRing.{0,w} R, BasisLaw V π μ v)
    (natural : ∀ (Y : Type w) [TopologicalSpace Y] (g : C(Y,X))
      (q : P (V.pullback g) ⟶ TopCat.of Y), Projection (V.pullback g) q →
      ∀ z : H R (P (V.pullback g)) d, Euler (V.pullback g) std z →
      ∃ F : P (V.pullback g) ⟶ P V, F ≫ π = q ≫ TopCat.ofHom g ∧ hPullback R F d v = z) :
    Formula V R std := by
  refine ⟨π,hp,empty_of_rank_zero V,v,hv,?_⟩
  intro μ
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  obtain ⟨a,ha⟩ := equation_exists V π μ v (basis μ)
  refine ⟨basis μ,a,ha,fun _ hb => equation_unique V (basis μ) hb ha,?_,?_⟩
  · exact presentation_of_basis (basis μ) (central_class _ v sign) _ ha
  · intro Y _ g q hq z hz
    obtain ⟨F,sq,rfl⟩ := natural Y g q hq z hz
    exact equation_pullback V ha g q F sq

section Geometry
open Bundles
variable {F : TopCat.{w}}

def project : P V ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Projective.base,Operations.chartBase V Projective.base (lineCoordinates V)⟩

def baseChange {Y : Type w} [TopologicalSpace Y] (g : C(Y,X)) :
    P (V.pullback g) ⟶ P V :=
  TopCat.ofHom ⟨fun p => ⟨g p.base,p.line⟩,by
    obtain ⟨e,he⟩ := (Operations.geometric.2.2.2 V g).1
    have h := (continuous_subtype_val.comp e.continuous).snd
    exact h.congr fun p => congrArg Prod.snd (he p.base p.line)⟩

theorem baseChange_square {Y : Type w} [TopologicalSpace Y] (g : C(Y,X))
    (q : P (V.pullback g) ⟶ TopCat.of Y) (hq : Projection (V.pullback g) q) :
    baseChange V g ≫ project V = q ≫ TopCat.ofHom g := by
  apply TopCat.ext
  intro p
  exact congrArg g (hq p).symm

def lineChart (e : Line K (Std K V.rank) ≃ₜ F) (x : X) :
    LocalChart (@Projective.base _ _ _ _ V) F := by
  let t := Operations.tr V x
  let h := (linearCharts V t).1
  exact {
    baseSet := t.baseSet
    isOpen_baseSet := t.open_baseSet
    trivialization := h.choose.trans ((Homeomorph.refl _).prodCongr e)
    over_base := fun p => congrArg (fun z => z.1.val) (h.choose_spec p) }

def lineBundle (e : Line K (Std K V.rank) ≃ₜ F) :
    OrdinaryBundle F (TopCat.of X) (P V) where
  proj := Projective.base
  continuous_proj := (project V).hom.continuous
  index := fun _ => PUnit.unit
  charts := fun _ => Set.range (lineChart V e)
  constant_index := by intros; exact Subsingleton.elim _ _
  covers x := ⟨lineChart V e x,⟨x,rfl⟩,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩

end Geometry

section RankZero
variable {S : Type u} [CommRing S]

/-- In rank zero the basis is empty. Monic division above also covers
this case, where the relation is the constant polynomial one. -/
theorem basis_zero (h : V.rank = 0) (μ : NaturalCohomologyRing.{u,w} S)
    (v : H S (P V) d) : BasisLaw V (project V) μ v := by
  letI : IsEmpty (P V) := empty_of_rank_zero V h
  letI := BLerayLocal.emptyStar μ (P V)
  letI : IsEmpty (Fin V.rank) := ⟨fun j => by have := j.isLt; omega⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩

end RankZero

section Coefficients
open P202Specs.SingularChains P202Specs.CohomologyPairs P202.CupProduct
variable {Y Z : TopCat.{w}} {n : ℕ} {S : Type u} [CommRing S]

theorem rep_exists (v : H S Y n) : ∃ f, Rep v f := by
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains S S Y).homologyπ (n : ℤ))).mp inferInstance v
  exact ⟨_,a,ha,fun _ => rfl⟩

theorem rep_unique {v z : H S Y n} {f} (h : Rep v f) (k : Rep z f) : v = z := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  apply congrArg _
  apply cocycleValue_injective S Y n
  apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S Y n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,ha,hb]

def extendCochain (S : Type u) [CommRing S] (a : Cochain ℤ Y n) : Cochain S Y n :=
  Finsupp.llift S S S _ (fun s => (a (Finsupp.single s 1) : S))

theorem extend_single (a : Cochain ℤ Y n) (s : Simplex Y n) :
    extendCochain S a (Finsupp.single s 1) = (a (Finsupp.single s 1) : S) := by
  simp [extendCochain,Finsupp.llift_apply,Finsupp.lift_apply]

theorem extend_delta (S : Type u) [CommRing S] (a : Cochain ℤ Y n) :
    delta S Y n (extendCochain S a) = extendCochain S (delta ℤ Y n a) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S Y (n+1))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,extend_single]
  change extendCochain S a (SingularChains.boundary S S Y n _) =
    (a (SingularChains.boundary ℤ ℤ Y n _) : S)
  rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
  simp only [map_sum,map_zsmul,extend_single,Int.cast_sum,zsmul_eq_mul,Int.cast_mul,
    Int.cast_id]

def extendCycle (S : Type u) [CommRing S] (a : (ordinaryCochains ℤ ℤ Y).cycles (n : ℤ)) :
    (ordinaryCochains S S Y).cycles (n : ℤ) :=
  cycleOfCochain S Y n (extendCochain S (cocycleValue ℤ Y n a)) (by
    rw [extend_delta,cocycleValue_delta]
    apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S Y (n+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,extend_single]
    simp)

theorem extendCycle_eq (S : Type u) [CommRing S]
    (a b : (ordinaryCochains ℤ ℤ Y).cycles ((n+1 : ℕ) : ℤ))
    (h : (ordinaryCochains ℤ ℤ Y).homologyπ ((n+1 : ℕ) : ℤ) a =
      (ordinaryCochains ℤ ℤ Y).homologyπ ((n+1 : ℕ) : ℤ) b) :
    (ordinaryCochains S S Y).homologyπ ((n+1 : ℕ) : ℤ) (extendCycle S a) =
      (ordinaryCochains S S Y).homologyπ ((n+1 : ℕ) : ℤ) (extendCycle S b) := by
  have he := sub_eq_zero.mpr h
  rw [← map_sub] at he
  obtain ⟨c,hc⟩ := (homologyπ_eq_zero_iff_positive ℤ Y n _).mp he
  rw [← sub_eq_zero,← map_sub,homologyπ_eq_zero_iff_positive]
  refine ⟨extendCochain S c,?_⟩
  rw [extend_delta,hc,cocycleValue_sub,cocycleValue_sub]
  simp only [extendCycle,cocycleValue_cycleOfCochain]
  apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S Y (n+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,extend_single,LinearMap.sub_apply,Int.cast_sub]

theorem change_exists (S : Type u) [CommRing S] (v : H ℤ Y (n+1)) :
    ∃ z : H S Y (n+1), ∀ f, Rep v f → Rep z (fun s => (f s : S)) := by
  obtain ⟨_,a,ha,_⟩ := rep_exists v
  refine ⟨(ordinaryCochains S S Y).homologyπ ((n+1 : ℕ) : ℤ) (extendCycle S a),?_⟩
  rintro f ⟨b,hb,hf⟩
  refine ⟨extendCycle S b,extendCycle_eq S b a (hb.trans ha.symm),fun s => ?_⟩
  rw [extendCycle,cocycleValue_cycleOfCochain,extend_single,hf]

open Opposite
open scoped Simplicial

theorem rep_pullback (g : Z ⟶ Y) {v : H S Y n} {f} (h : Rep v f) :
    Rep (hPullback S g n v) (fun s => f ((TopCat.toSSet.map g).app (op ⦋n⦌) s)) := by
  obtain ⟨a,rfl,ha⟩ := h
  rw [hPullback_homologyπ]
  refine ⟨_,rfl,fun s => ?_⟩
  rw [cocycleValue_pullback]
  change cocycleValue S Y n a (((chainMap S S g).f n).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single,ha]

theorem change_pullback (g : Z ⟶ Y) {v : H ℤ Y (n+1)} {z : H S Y (n+1)}
    (hz : ∀ f, Rep v f → Rep z (fun s => (f s : S))) :
    ∀ f, Rep (hPullback ℤ g (n+1) v) f →
      Rep (hPullback S g (n+1) z) (fun s => (f s : S)) := by
  obtain ⟨z',hz'⟩ := change_exists S (hPullback ℤ g (n+1) v)
  obtain ⟨f,hf⟩ := rep_exists v
  have he := rep_unique (rep_pullback g (hz f hf)) (hz' _ (rep_pullback g hf))
  rw [he]
  exact hz'

end Coefficients

theorem power_expansion {A : Type*} [CommRing A] [Nontrivial A]
    {B : Type*} [Ring B] [Module A B] {m : ℕ} (p : Polynomial A)
    (hp : p.Monic) (hm : p.natDegree = m) (e : AdjoinRoot p ≃+* B)
    (hs : ∀ (r : A) y, e (r • y) = r • e y) :
    Function.Bijective (fun c : Fin m → A =>
      ∑ i, c i • (e (AdjoinRoot.root p)) ^ i.val) := by
  subst m
  let b := AdjoinRoot.powerBasis' hp
  have h := e.bijective.comp b.basis.equivFun.symm.bijective
  have he : e ∘ b.basis.equivFun.symm =
      fun c : Fin b.dim → A => ∑ i, c i • (e b.gen) ^ i.val := by
    funext c
    simp only [Function.comp_apply,Module.Basis.equivFun_symm_apply,map_sum,hs,
      b.basis_eq_pow,map_pow]
  rw [he] at h
  exact h

section Uniqueness
open EulerSpec
private theorem transport_injective {Y : TopCat.{w}} {m : ℕ} (h : d = m)
    {v z : H R Y d} (e : (h ▸ v : H R Y m) = (h ▸ z : H R Y m)) : v = z := by
  cases h
  exact e

attribute [-instance] AddCommGroup.toIntModule in
theorem euler_unique {std : E d → K} {v z : H R (P V) d}
    (hv : Euler V std v) (hz : Euler V std z) : v = z := by
  obtain ⟨D⟩ := hv.1
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler D.W D.O D.pos)
  exact transport_injective D.rank.symm (rep_unique (hv.2 D a ha) (hz.2 D a ha))

end Uniqueness

theorem basis_of_expansion {S : Type*} [Ring S] {M : Type*} [AddCommGroup M] [Module S M] {r : ℕ}
    (z : Fin r → M) (hz : Function.Bijective (fun a : Fin r → S => ∑ i, a i • z i)) :
    ∃ b : Module.Basis (Fin r) S M, ∀ j, b j = z j := by
  let f : (Fin r → S) →ₗ[S] M :=
    { toFun := fun a => ∑ i, a i • z i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  let e := LinearEquiv.ofBijective f hz
  refine ⟨Module.Basis.ofEquivFun e.symm,fun j => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  change (∑ i, (Pi.single j (1 : S) : Fin r → S) i • z i) = z j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,zero_smul]
  · simp

/-- With scalars acting through the ring map, bijective expansion gives
a basis of the underlying left module, including over a noncommutative ring. -/
theorem expand_basis {A B : Type*} [Ring A] [Ring B]
    {f : A →+* B} {x : B} {r : ℕ} (h : Function.Bijective (expand f x r)) :
    letI := Module.compHom B f
    ∃ b : Module.Basis (Fin r) A B, ∀ j, b j = x ^ j.val := by
  letI := Module.compHom B f
  exact basis_of_expansion (S := A) (fun j : Fin r => x ^ j.val) h

section Powers
open Bundles P202.Cellular LerayHirsch
variable {S : Type u} [CommRing S] {F : TopCat.{w}}

def FibrePowers (e : Line K (Std K V.rank) ≃ₜ F)
    (μ : NaturalCohomologyRing.{u,w} S) (v : H S (P V) d) : Prop :=
  ∀ x : X,
    let B := lineBundle V e
    letI := (μ.ring (Fibre B x)).gradedRing
    Function.Bijective (fun a : Fin V.rank → S =>
      ∑ j, a j • (DirectSum.of _ d (hPullback S (inclusion B x) d v)) ^ j.val)

theorem basis_of_fibre_powers [CWStructure F] [Finite (Σ n, Cell F n)]
    (e : Line K (Std K V.rank) ≃ₜ F)
    (hf : Module.Free S (HStar S F)) (hn : Module.Finite S (HStar S F))
    (μ : NaturalCohomologyRing.{u,w} S) (v : H S (P V) d) (hp : FibrePowers V e μ v) :
    BasisLaw V (project V) μ v := by
  let B := lineBundle V e
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  choose b hb using fun j : Fin V.rank => power_degree (μ.ring (P V)) v j.val
  refine total_basis (r := V.rank) (project V) μ v b hb ?_
  apply (lerayHirsch S (TopCat.of X) (P V) F hf hn B V.rank
    (fun j => d*j.val) b ?_).2 μ
  intro x
  letI := (μ.ring (Fibre B x)).gradedRing
  letI := (μ.ring (Fibre B x)).algebra
  obtain ⟨c,hc⟩ := basis_of_expansion (S := S)
    (fun j : Fin V.rank => (DirectSum.of _ d (hPullback S (inclusion B x) d v)) ^ j.val)
    (hp x)
  refine ⟨c,fun j => ?_⟩
  rw [hc,← μ.pullback_homogeneous,← μ.pullback_homogeneous,← map_pow,hb]

end Powers

section Model
open Bundles P202.Cellular LerayHirsch
variable {F : TopCat.{w}} {S : Type u} [CommRing S]

def fibreIso (e : Line K (Std K V.rank) ≃ₜ F) (x : X) :
    F ≅ Fibre (lineBundle V e) x :=
  TopCat.isoOfHomeo (fibreHomeo (lineBundle V e) (lineChart V e x)
    ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩)

def fibreMap (e : Line K (Std K V.rank) ≃ₜ F) (x : X) : F ⟶ P V :=
  (fibreIso V e x).hom ≫ inclusion (lineBundle V e) x

theorem basis_of_model [CWStructure F] [Finite (Σ n, Cell F n)]
    (e : Line K (Std K V.rank) ≃ₜ F) (μ : NaturalCohomologyRing.{u,w} S)
    (v : H S (P V) d) (z : H S F d)
    (hz : letI := (μ.ring F).gradedRing
          Function.Bijective (fun c : Fin V.rank → S =>
            ∑ i, c i • (DirectSum.of _ d z)^i.val))
    (h : ∀ x : X, hPullback S (fibreMap V e x) d v = z) :
    BasisLaw V (project V) μ v := by
  letI := (μ.ring F).gradedRing
  letI := (μ.ring F).algebra
  obtain ⟨b,_⟩ := basis_of_expansion (S := S)
    (fun i : Fin V.rank => (DirectSum.of _ d z)^i.val) hz
  apply basis_of_fibre_powers V e (Module.Free.of_basis b) (Module.Finite.of_basis b)
  intro x
  let B := lineBundle V e
  letI := (μ.ring (Fibre B x)).gradedRing
  letI := (μ.ring (Fibre B x)).algebra
  let i := fibreIso V e x
  let f := fun a : Fin V.rank → S =>
    ∑ j, a j • (DirectSum.of _ d (hPullback S (inclusion B x) d v)) ^ j.val
  have eq : (starEquiv μ i) ∘ f =
      fun c : Fin V.rank → S => ∑ j, c j • (DirectSum.of _ d z)^j.val := by
    funext c
    change μ.pullback i.hom (f c) = _
    have he : hPullback S i.hom d (hPullback S (inclusion B x) d v) = z :=
      (compH i.hom (inclusion B x) d v).trans (h x)
    simp only [f,map_sum,map_smul,map_pow]
    rw [μ.pullback_homogeneous i.hom d _,he]
  have bij : Function.Bijective ((starEquiv μ i) ∘ f) := eq.symm ▸ hz
  exact ⟨fun a b hab => bij.1 (congrArg (starEquiv μ i) hab),fun y => by
    obtain ⟨c,hc⟩ := bij.2 (starEquiv μ i y)
    exact ⟨c,(starEquiv μ i).injective hc⟩⟩

end Model

section OrdinaryImage
open EulerSpec ThomSpec P202.CupProduct P202Specs.SingularChains P202Specs.CohomologyPairs
open Top03Specs.LocalSingular (vertex simplexArrow)
open LocalSystems (System constant RelativeCochain relativeCoboundary Fiber faceTransport)
attribute [-instance] AddCommGroup.toIntModule
variable {L : System.{0,0,w} ℤ X}
  (φ : L ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))

def imageCochain (n : ℕ) (a : RelativeCochain (base X) L n) :
    Cochain R (TopCat.of X) n :=
  Finsupp.llift R R R _ (fun s => φ.app ⟨vertex s 0⟩ (a.val s))

theorem image_single (n : ℕ) (a : RelativeCochain (base X) L n)
    (s : Simplex (TopCat.of X) n) :
    imageCochain φ n a (Finsupp.single s 1) = φ.app ⟨vertex s 0⟩ (a.val s) := by
  simp [imageCochain,Finsupp.llift_apply,Finsupp.lift_apply]

theorem image_delta (n : ℕ) (a : RelativeCochain (base X) L n) :
    delta R (TopCat.of X) n (imageCochain φ n a) =
      imageCochain φ (n+1) (relativeCoboundary (base X) L n a) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of X) (n+1))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,image_single]
  change imageCochain φ n a (SingularChains.boundary R R (TopCat.of X) n _) =
    φ.app ⟨vertex s 0⟩ (LocalSystems.coboundary L n a.val s)
  rw [P202.SingularChains.boundary_single,Compare.coboundary_eval,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,image_single]
  have nat (y : Fiber L s) :
      φ.app ⟨vertex (face i s) 0⟩ (faceTransport L i s y) = φ.app ⟨vertex s 0⟩ y :=
    congrArg (fun f : Fiber L s ⟶ ModuleCat.of ℤ R => f y)
      (φ.naturality (simplexArrow (SimplexCategory.δ i).op s))
  rw [← nat,LinearEquiv.apply_symm_apply]

def imageCycle (n : ℕ) (a : cycles ℤ (base X) L n) :
    (ordinaryCochains R R (TopCat.of X)).cycles (n : ℤ) :=
  cycleOfCochain R (TopCat.of X) n (imageCochain φ n a.val) (by
    rw [image_delta,LinearMap.mem_ker.mp a.property]
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of X) (n+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,image_single]
    exact map_zero _)

theorem image_exists (n : ℕ) (c : localH ℤ (base X) L (n+1)) :
    ∃ v : H R (TopCat.of X) (n+1), ∀ a : cycles ℤ (base X) L (n+1),
      Submodule.Quotient.mk a = c →
      Rep v (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s)) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨(ordinaryCochains R R (TopCat.of X)).homologyπ ((n+1 : ℕ) : ℤ)
    (imageCycle φ _ z),fun a ha => ⟨imageCycle φ _ a,?_,?_⟩⟩
  · have h := (Submodule.Quotient.eq _).mp ha
    change a.val - z.val ∈ boundaries ℤ (base X) L (n+1) at h
    obtain ⟨b,hb⟩ := h
    rw [← sub_eq_zero,← map_sub,homologyπ_eq_zero_iff_positive]
    refine ⟨imageCochain φ n b,?_⟩
    rw [image_delta,hb,cocycleValue_sub]
    simp only [imageCycle,cocycleValue_cycleOfCochain]
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of X) (n+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,LinearMap.sub_apply,image_single,image_single,image_single]
    exact map_sub _ _ _
  · intro s
    rw [imageCycle,cocycleValue_cycleOfCochain,image_single]

end OrdinaryImage

section Transport
open EulerSpec ThomSpec LocalSystems
open Top03Specs.LocalSingular (vertex)
attribute [-instance] AddCommGroup.toIntModule
variable {Y : Type w} [TopologicalSpace Y]
  {A : System.{0,0,w} ℤ X} {B : System.{0,0,w} ℤ Y}
  {n m : ℕ}

def IsImage (φ : A ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (c : localH ℤ (base X) A n) (hr : n = d) (v : H R (TopCat.of X) d) : Prop :=
  ∀ a : cycles ℤ (base X) A n, Submodule.Quotient.mk a = c →
    Rep (n := n) (hr.symm ▸ v) (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s))

theorem isImage_exists (φ : A ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (c : localH ℤ (base X) A n) (hr : n = d) (hn : 0 < n) :
    ∃ v, IsImage φ c hr v := by
  subst d
  cases n with
  | zero => omega
  | succ k => exact image_exists φ k c

theorem image_pullback (φ : A ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (ψ : B ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ R))
    (f : C(X,Y)) (η : A ≅ pullback (TopCat.ofHom f) B)
    (hφ : ∀ x (b : B.obj ⟨f x⟩), φ.app ⟨x⟩ (η.inv.app ⟨x⟩ b) = ψ.app ⟨f x⟩ b)
    {c : localH ℤ (base X) A n} {c' : localH ℤ (base Y) B m}
    (hn : 0 < n) (hr : n = d) (hs : m = d)
    (hc : EulerLawsSpec.pulls f (B := B) η (hr.trans hs.symm) c c')
    {v : H R (TopCat.of Y) d} (hv : IsImage ψ c' hs v) :
    IsImage φ c hr (hPullback R (TopCat.ofHom f) d v) := by
  subst n
  subst m
  obtain ⟨a,b,ha,hb,hab⟩ := hc
  obtain ⟨z,hz⟩ := isImage_exists φ c rfl hn
  have he : z = hPullback R (TopCat.ofHom f) d v := by
    have h := hz a ha
    change a.val.val = pull (TopCat.ofHom f) (K := B) η.inv d b.val.val at hab
    rw [hab] at h
    simp only [Compare.pull_eval,hφ] at h
    exact rep_unique h (rep_pullback (TopCat.ofHom f) (hv b hb))
  rw [← he]
  exact hz

theorem dual_image {std : E d → K} (D : DualData V R std) :
    ∃ v, IsImage D.φ (integralEuler D.W D.O D.pos) D.rank v :=
  isImage_exists D.φ _ D.rank D.pos

/-- Compatibility of the coefficient morphisms on local homology suffices
to transport the ordinary Euler representative along a bundle map. -/
theorem image_of_bundle_map
    (U : VBundle ℝ X) (O : BOrientationSpec.Orientation U)
    (W : VBundle ℝ Y) (D : BOrientationSpec.Orientation W)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (ψ : D.system ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ R))
    (f : C(X,Y)) (a : ∀ x, U.E x ≃L[ℝ] W.E (f x))
    (hc : Continuous (fun p : U.Total => (⟨f p.1,a p.1 p.2⟩ : W.Total)))
    (hu : 0 < U.rank) (hw : 0 < W.rank) (hr : U.rank = d) (hs : W.rank = d)
    (compat : ∀ x z, φ.app ⟨x⟩ (O.fiber x z) =
      ψ.app ⟨f x⟩ (D.fiber (f x) (ThomClassSpec.homologyMap U W f a (hr.trans hs.symm) x z)))
    {v : H R (TopCat.of Y) d} (hv : IsImage ψ (integralEuler W D hw) hs v) :
    IsImage φ (integralEuler U O hu) hr (hPullback R (TopCat.ofHom f) d v) := by
  obtain ⟨η,hη,hp,_⟩ := EulerLaws.natural U O W D f a hc (hr.trans hs.symm) hu ℤ
  refine image_pullback φ ψ f η ?_ hu hr hs hp hv
  intro x b
  obtain ⟨z,hz⟩ := (O.fiber x).surjective (η.inv.app ⟨x⟩ b)
  rw [← hz,compat,← hη,hz]
  have h := ConcreteCategory.congr_hom (η.inv_hom_id_app ⟨x⟩) b
  exact congrArg (fun y => ψ.app ⟨f x⟩ y) h

end Transport
set_option maxHeartbeats 1200000
section Comparison
open Bundles.Projective Topology Filter
open private graph_mem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
variable {K : Type} [RCLike K] {n k l : ℕ}

def spanLine (v : NZ K n) : Line K (Std K (n+1)) :=
  ⟨Submodule.span K {v.val},finrank_span_singleton v.property⟩

theorem spanLine_surj : Function.Surjective (spanLine (K := K) (n := n)) := by
  intro p
  obtain ⟨v,hv,h⟩ := finrank_eq_one_iff'.mp p.property
  refine ⟨⟨v.val,Subtype.coe_injective.ne hv⟩,Subtype.ext ?_⟩
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr v.property) ?_
  intro w hw
  obtain ⟨c,hc⟩ := h ⟨w,hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

lemma graph_rank (e : (Std K k × Std K l) ≃ₗ[K] Std K (n+1))
    (t : Matrix (Fin l) (Fin k) K) : Module.finrank K (graphChart e t) = k := by
  let f := e.toLinearMap.comp ((LinearMap.id : Std K k →ₗ[K] _).prod (Matrix.toLin' t))
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.injective h)
  have he : graphChart e t = LinearMap.range f := by
    ext x
    exact graph_mem e t x
  rw [he,LinearMap.finrank_range_of_inj hi]
  simp [Std]

def slope (e : (Std K 1 × Std K l) ≃ₗ[K] Std K (n+1))
    (v : NZ K n) : Matrix (Fin l) (Fin 1) K :=
  Matrix.of fun i _ => (e.symm v.val).2 i / (e.symm v.val).1 0

lemma slope_graph (e : (Std K 1 × Std K l) ≃ₗ[K] Std K (n+1))
    (v : NZ K n) (h : (e.symm v.val).1 0 ≠ 0) :
    graphChart e (slope e v) = (spanLine v).val := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rw [graph_mem]
    refine ⟨(e.symm v.val).1,?_⟩
    apply e.symm.injective
    rw [e.symm_apply_apply]
    refine Prod.ext rfl ?_
    funext i
    simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,slope,div_mul_cancel₀ _ h]
  · rw [graph_rank]
    exact (spanLine v).property

lemma spanLine_cont : Continuous (spanLine (K := K) (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨k,l,e,U,hU,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨t,ht,he⟩
  change graphChart e t = (spanLine v).val at he
  have hk := graph_rank e t
  rw [he,(spanLine v).property] at hk
  subst k
  have hv : v.val ∈ graphChart e t := he.symm ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a,ha⟩ := (graph_mem _ _ _).mp hv
  have hb : e.symm v.val = (a,Matrix.toLin' t a) := by rw [← ha,e.symm_apply_apply]
  have hn : (e.symm v.val).1 0 ≠ 0 := by
    rw [hb]
    intro h
    have az : a = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact h
    apply v.property
    rw [← ha,az,map_zero]
    exact map_zero e
  have hs : slope e v = t := by
    rw [hb] at hn
    ext i j
    simp [slope,hb,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Subsingleton.elim j 0,
      mul_div_cancel_right₀ _ (show a 0 ≠ 0 from hn)]
  have hc : Continuous (fun w : NZ K n => e.symm w.val) :=
    e.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val
  have hd := (continuous_apply 0).comp hc.fst
  have cs : ContinuousAt (slope e) v := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact ((continuous_apply i).comp hc.snd).continuousAt.div hd.continuousAt hn
  filter_upwards [cs.preimage_mem_nhds (hU.mem_nhds (hs.symm ▸ ht)),
    (isOpen_ne_fun hd continuous_const).mem_nhds hn] with w hw hw'
  exact ⟨_,hw,slope_graph e w hw'⟩

def pivotSplit (K : Type) [RCLike K] (i : Fin (n+1)) :
    (Std K 1 × Std K n) ≃ₗ[K] Std K (n+1) :=
  ((LinearEquiv.funUnique (Fin 1) K K).prodCongr (LinearEquiv.refl K _)).trans
    (LinearEquiv.symm {
      toEquiv := (Fin.insertNthEquiv (fun _ => K) i).symm
      map_add' := by intros; rfl
      map_smul' := by intros; rfl })

lemma spanLine_open : IsOpenMap (spanLine (K := K) (n := n)) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp v.property
  let e := pivotSplit K i
  let a := (e.symm v.val).1
  have ha : a ≠ 0 := fun h => hi (congrFun h 0)
  let g (t : Matrix (Fin n) (Fin 1) K) : NZ K n :=
    ⟨e (a,Matrix.toLin' t a),fun h => ha (congrArg Prod.fst
      (e.injective (h.trans (map_zero e).symm)))⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    apply e.toContinuousLinearEquiv.continuous.comp
    exact continuous_const.prodMk (continuous_id.matrix_mulVec continuous_const)
  have hg : g (slope e v) = v := by
    apply Subtype.ext
    apply e.symm.injective
    change e.symm (e _) = _
    rw [e.symm_apply_apply]
    refine Prod.ext rfl ?_
    funext j
    have hn : (e.symm v.val).1 0 ≠ 0 := hi
    simp [a,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,slope,div_mul_cancel₀ _ hn]
  have ho : IsOpen (graphChart e '' (g ⁻¹' U)) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨1,n,e,_,hU.preimage cg,rfl⟩
  apply mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds
    ⟨slope e v,show g (slope e v) ∈ U by rwa [hg],slope_graph e v hi⟩)
  rintro p ⟨t,ht,hp⟩
  refine ⟨g t,ht,Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change graphChart e t = p.val at hp
    rw [← hp,graph_mem]
    exact ⟨a,rfl⟩
  · exact (spanLine (g t)).property.trans p.property.symm

lemma spanLine_eq (v w : NZ K n) : spanLine v = spanLine w ↔ line v = line w := by
  rw [line_eq,← Subtype.val_inj,eq_comm]
  exact Submodule.span_singleton_eq_span_singleton

def standardLine (p : Line K (Std K (n+1))) : Lines K n :=
  line (spanLine_surj p).choose

lemma standardLine_span (v : NZ K n) : standardLine (spanLine v) = line v :=
  (spanLine_eq _ _).mp (spanLine_surj (spanLine v)).choose_spec

/-- The graph topology and the finite Grassmannian model present the
same quotient of the space of nonzero vectors. -/
def standardHomeo (K : Type) [RCLike K] (n : ℕ) :
    Line K (Std K (n+1)) ≃ₜ Lines K n := by
  have q := (spanLine_open (K := K) (n := n)).isQuotientMap spanLine_cont spanLine_surj
  have he : standardLine ∘ (spanLine (K := K) (n := n)) = line := funext standardLine_span
  refine IsHomeomorph.homeomorph standardLine
    (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨?_,?_⟩)
  · apply IsQuotientMap.of_comp_isQuotientMap q
    rw [he]
    exact line_quotient
  · intro p r
    obtain ⟨v,rfl⟩ := spanLine_surj p
    obtain ⟨w,rfl⟩ := spanLine_surj r
    rw [standardLine_span,standardLine_span,spanLine_eq]
    exact id

lemma standardHomeo_symm (v : NZ K n) :
    (standardHomeo K n).symm (line v) = spanLine v :=
  (standardHomeo K n).symm_apply_eq.mpr (standardLine_span v).symm

def restrictPad (p : Lines K n) : p.space ≃ₗ[K] ((standardHomeo K n).symm p).val := by
  let f : p.space →ₗ[K] Std K (n+1) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp p.space.subtype
  have hm (v : p.space) : f v ∈ ((standardHomeo K n).symm p).val := by
    obtain ⟨x,rfl⟩ := line_quotient.surjective p
    rw [standardHomeo_symm]
    have hv := (line_span x).le v.property
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c,hc⟩ := hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,funext fun i => ?_⟩
    change c * x.val i = v.val i.val
    simpa only [Pi.smul_apply,smul_eq_mul,pad_apply] using congrFun hc i.val
  let g := f.codRestrict _ hm
  refine LinearEquiv.ofBijective g ?_
  obtain ⟨i,hi⟩ := domain_cover p
  have inj : Function.Injective g := fun v w h =>
    Subtype.ext (pivot_inj i p hi v.property w.property (congrFun (congrArg Subtype.val h) i))
  obtain ⟨b,_⟩ := pivot_linear i p hi
  haveI : FiniteDimensional K p.space := Module.Finite.equiv b.symm
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (b.finrank_eq.trans ((Module.finrank_self K).trans ((standardHomeo K n).symm p).property.symm))).mp inj⟩

lemma restrictPad_apply (p : Lines K n) (v : p.space) (i : Fin (n+1)) :
    (restrictPad p v).val i = v.val i.val := rfl
end Comparison

section Sections
open Bundles.Projective Topology Filter

lemma local_vector {r : ℕ} (p : Line K (Std K r)) :
    ∃ (s : Set (Line K (Std K r))) (v : Line K (Std K r) → Std K r),
      IsOpen s ∧ p ∈ s ∧ ContinuousOn v s ∧ ∀ q ∈ s, v q ∈ q.val ∧ v q ≠ 0 := by
  cases r with
  | zero =>
    have h := Submodule.finrank_le p.val
    simp [p.property,Std] at h
  | succ n =>
    let e := standardHomeo K n
    obtain ⟨i,hi⟩ := domain_cover (e p)
    let v (q : Line K (Std K (n+1))) := Bundles.Projective.insert i (affine i (e q))
    refine ⟨e ⁻¹' domain i,fun q => (v q).val,(domain_open i).preimage e.continuous,hi,?_,?_⟩
    · apply continuous_subtype_val.comp_continuousOn
      apply (insert_cont i).comp_continuousOn
      exact continuousOn_pi.mpr fun j =>
        (ratio_cont i (i.succAbove j)).comp e.continuous.continuousOn (fun _ h => h)
    · intro q hq
      have he : spanLine (v q) = q := by
        rw [← standardHomeo_symm]
        exact (congrArg e.symm (insert_affine i (e q) hq)).trans (e.symm_apply_apply q)
      exact ⟨(congrArg Subtype.val he).le (Submodule.mem_span_singleton_self _),(v q).property⟩

lemma taut_section (p : Projective V) :
    ∃ (s : Set (Projective V)) (v : ∀ q : Projective V, q.line.val),
      IsOpen s ∧ p ∈ s ∧ (∀ q, v q ≠ 0) ∧
      ContinuousOn (fun q => (⟨q,v q⟩ : Tautological V)) s := by
  classical
  let e := trivializationAt V.F V.E p.base
  have hp : p.base ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  obtain ⟨t,u,ht,hu,hc,hm⟩ := local_vector (lineCoordinates V e p hp)
  let s := {q : Projective V | ∃ h : q.base ∈ e.baseSet, lineCoordinates V e q h ∈ t}
  have hs : IsOpen s := by
    have op : IsOpen {q : Projective V | ∃ h : q.base ∈ e.baseSet,
        (q.base,lineCoordinates V e q h) ∈ Set.univ ×ˢ t} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨e,inferInstance,_,isOpen_univ.prod ht,rfl⟩
    simpa [s] using op
  have h (q : s) : q.val.base ∈ e.baseSet := q.property.choose
  let l (q : s) := lineCoordinates V e q.val (h q)
  have hl (q : s) : l q ∈ t := q.property.choose_spec
  let a (q : s) := coordinates V e q.val.base (h q)
  have ha (q : s) : (a q).symm (u (l q)) ∈ q.val.line.val := by
    obtain ⟨w,hw,he⟩ := (hm (l q) (hl q)).1
    change a q w = _ at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact hw
  let b (q : s) : q.val.line.val := ⟨_,ha q⟩
  have hn (q : s) : b q ≠ 0 := by
    intro hz
    exact (hm (l q) (hl q)).2 ((a q).symm.injective
      ((congrArg Subtype.val hz).trans (map_zero _).symm))
  let dflt (q : Projective V) := (finrank_eq_one_iff'.mp q.line.property).choose
  let v (q : Projective V) : q.line.val := if hq : q ∈ s then b ⟨q,hq⟩ else dflt q
  refine ⟨s,v,hs,⟨hp,hu⟩,?_,?_⟩
  · intro q
    unfold v
    split
    · exact hn _
    · exact (finrank_eq_one_iff'.mp q.line.property).choose_spec.1
  · have c := (chart_out V Projective.base (lineCoordinates V) e).comp
      (continuous_subtype_val.subtype_mk h)
    have cl : Continuous l := c.snd
    have cb : Continuous (fun q : s => (⟨q.val.base,(b q).val⟩ : V.Total)) :=
      from_std V e (continuous_subtype_val.comp c.fst) h (hc.comp_continuous cl hl)
    rw [continuousOn_iff_continuous_domRestrict]
    have ct : Continuous (fun q : s => (⟨q.val,b q⟩ : Tautological V)) :=
      continuous_induced_rng.mpr (continuous_subtype_val.prodMk cb)
    apply ct.congr
    intro q
    change (⟨q.val,b q⟩ : Tautological V) = ⟨q.val,v q.val⟩
    simp [v,q.property]

end Sections

section Inverse
open Bundle FiberBundle Topology Filter
variable {Z : Type w} [TopologicalSpace Z]

/-- Recover continuity of a bundle-valued map from its values under
a continuous family of linear isomorphisms, by local matrix inversion. -/
lemma lift_continuousOn (W : VBundle ℝ X) {f : Z → X} (hf : Continuous f)
    (b : ∀ z, W.E (f z) ≃L[ℝ] K)
    {s : Set Z} (hs : IsOpen s)
    (hb : ∀ (t : Set Z), t ⊆ s → ∀ v : ∀ z, W.E (f z),
      ContinuousOn (fun z => (⟨f z,v z⟩ : W.Total)) t →
      ContinuousOn (fun z => b z (v z)) t)
    (v : ∀ z, W.E (f z)) (hv : ContinuousOn (fun z => b z (v z)) s) :
    ContinuousOn (fun z => (⟨f z,v z⟩ : W.Total)) s := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_totalSpace]
  refine ⟨hf.continuousAt,?_⟩
  let e := trivializationAt W.F W.E (f p)
  let t := s ∩ f ⁻¹' e.baseSet
  have ht : t ∈ 𝓝 p :=
    inter_mem (hs.mem_nhds hp) ((e.open_baseSet.preimage hf).mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  let g (z : Z) : W.F →L[ℝ] K := (b z).toContinuousLinearMap.comp (e.symmL ℝ (f z))
  have hg : ContinuousOn g t := by
    rw [continuousOn_clm_apply]
    intro a
    apply hb t Set.inter_subset_left (fun z => e.symmL ℝ (f z) a)
    refine ((e.continuousOn_symm_prodMk_left (v := a)).comp (hf.continuousOn (s := t))
      (fun z hz => hz.2)).congr ?_
    intro z hz
    dsimp only
    rw [e.symmL_apply hz.2]
    exact (e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) (f z) hz.2 a).symm
  let u (z : Z) (h : z ∈ t) := (e.continuousLinearEquivAt ℝ (f z) h.2).symm.trans (b z)
  have he (z : Z) (h : z ∈ t) : g z = (u z h).toContinuousLinearMap := by
    ext a : 1
    change b z (e.symmL ℝ (f z) a) = _
    rw [e.symmL_apply h.2]
    rfl
  haveI : CompleteSpace W.F := FiniteDimensional.complete ℝ _
  have ci : ContinuousAt ContinuousLinearMap.inverse (g p) := by
    rw [he p (mem_of_mem_nhds ht)]
    exact (contDiffAt_map_inverse (n := 1) _).continuousAt
  have h := (ci.comp (hg.continuousAt ht)).clm_apply (hv.continuousAt (hs.mem_nhds hp))
  apply h.congr
  filter_upwards [ht] with z hz
  simp only [Function.comp_apply,he z hz,ContinuousLinearMap.inverse_equiv]
  change (e.continuousLinearEquivAt ℝ (f z) hz.2) ((b z).symm (b z (v z))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
end Inverse

section Evaluation
variable {std : E d → K} (D : DualData V R std)

def evalIso (p : Projective V) (v : p.line.val) (hv : v ≠ 0) :
    D.W.E p ≃L[ℝ] K := by
  let L : D.W.E p →ₗ[ℝ] K := {
    toFun w := D.identify p w v
    map_add' := by intros; simp
    map_smul' := by
      intro c w
      rw [D.scalar,LinearMap.smul_apply, RCLike.real_smul_eq_coe_mul]
      rfl }
  refine (LinearEquiv.ofBijective L ⟨?_,?_⟩).toContinuousLinearEquiv
  · intro a b h
    apply (D.identify p).injective
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp p.line.property z
    rw [map_smul,map_smul]
    exact congrArg (c • ·) h
  · obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hv
    intro t
    refine ⟨(D.identify p).symm (t • l),?_⟩
    change D.identify p ((D.identify p).symm _) v = _
    rw [AddEquiv.apply_symm_apply,LinearMap.smul_apply,hl,smul_eq_mul,mul_one]

lemma evalIso_apply (p : Projective V) (v : p.line.val) (hv : v ≠ 0) (w : D.W.E p) :
    evalIso V D p v hv w = D.identify p w v := rfl

variable {Z : Type w} [TopologicalSpace Z]

lemma eval_continuousOn {f : Z → Projective V}
    (v : ∀ z, (f z).line.val) (a : ∀ z, D.W.E (f z)) {s : Set Z}
    (hv : ContinuousOn (fun z => (⟨f z,v z⟩ : Tautological V)) s)
    (ha : ContinuousOn (fun z => (⟨f z,a z⟩ : D.W.Total)) s) :
    ContinuousOn (fun z => D.identify (f z) (a z) (v z)) s := by
  let g (z : Z) : {z : D.W.Total × Tautological V // z.1.1 = z.2.base} :=
    ⟨(⟨f z,a z⟩,⟨f z,v z⟩),rfl⟩
  have hg : ContinuousOn g s := continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp (ha.prodMk hv)).subtype_mk _)
  exact D.evaluation.comp_continuousOn hg

lemma lift_by_evaluation {f : Z → Projective V} (hf : Continuous f)
    (v : ∀ z, (f z).line.val) (hn : ∀ z, v z ≠ 0)
    (a : ∀ z, D.W.E (f z)) {s : Set Z} (hs : IsOpen s)
    (hv : ContinuousOn (fun z => (⟨f z,v z⟩ : Tautological V)) s)
    (ha : ContinuousOn (fun z => D.identify (f z) (a z) (v z)) s) :
    ContinuousOn (fun z => (⟨f z,a z⟩ : D.W.Total)) s :=
  lift_continuousOn D.W hf (fun z => evalIso V D _ (v z) (hn z)) hs
    (fun _ ht w hw => eval_continuousOn V D v w (hv.mono ht) hw) a ha

end Evaluation

section Signs
open LinearSignSpec

/-- A change of generator by a scalar preserves the chosen coefficient. -/
def ScalarSign (R : Type) [CommRing R] (std : E d → K) : Prop :=
  ∀ {m : ℕ} (h : m = d) (f : E m ≃L[ℝ] E m) (a : K),
    (∀ z, std (h ▸ f z) = a * std (h ▸ z)) → (sign f : R) = 1

lemma real_scalarSign : ScalarSign (ZMod 2) (d := 1) (fun z => z 0) := by
  intro m h f a _
  unfold sign
  split
  · simp
  · norm_num
    decide

lemma complex_scalarSign : ScalarSign ℤ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) := by
  intro m h f a hf
  subst m
  rw [ProjectiveDualExistence.positive ProjectiveDualExistence.complexStd.toContinuousLinearEquiv
    f a hf,Int.cast_one]
end Signs

section LocalOrientation
open LinearSignSpec P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open LocalSystems
attribute [-instance] AddCommGroup.toIntModule

/-- A test vector on which both frames can be evaluated detects the scalar
relating the two ordered bases of the realified dual line. -/
lemma compare_frames
    {std : E d → K} (hs : ScalarSign R std)
    {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
    {n m : ℕ} (hn : n = d) (hm : m = d) (a : A ≃L[ℝ] B)
    (b : E n ≃L[ℝ] A) (c : E m ≃L[ℝ] B)
    (φ : relativeHomology ℤ ℤ (localPair A 0) n →ₗ[ℤ] R)
    (ψ : relativeHomology ℤ ℤ (localPair B 0) m →ₗ[ℤ] R)
    (hφ : ∀ g, Oriented ℤ b 1 g → φ g = 1)
    (hψ : ∀ g, Oriented ℤ c 1 g → ψ g = 1)
    (L : B → K) (s t : K) (ht : t ≠ 0)
    (hb : ∀ z, L (a (b z)) = std (hn ▸ z) * s)
    (hc : ∀ z, L (c z) = std (hm ▸ z) * t)
    (z : relativeHomology ℤ ℤ (localPair A 0) n) :
    φ z = ψ (cast (congrArg (fun k : ℕ => ↥(relativeHomology ℤ ℤ (localPair B 0) k))
      (hn.trans hm.symm)) ((relativeHomologyFunctor ℤ ℤ n).map (induced a) z)) := by
  subst n
  subst m
  let f := (b.trans a).trans c.symm
  have hsign : (sign f : R) = 1 := by
    apply hs rfl f (s / t)
    intro x
    change std (c.symm (a (b x))) = _
    have h := hc (c.symm (a (b x)))
    rw [c.apply_symm_apply,hb] at h
    rw [div_mul_eq_mul_div,eq_div_iff ht,mul_comm s]
    exact h.symm
  obtain ⟨u,⟨hu,hg⟩,_⟩ := DLinearSign.generators ℤ _ _ b 1
  obtain ⟨v,⟨hv,_⟩,_⟩ := DLinearSign.generators ℤ _ _ c 1
  obtain ⟨k,hk⟩ := hg.2 z
  have hk' : k • u = z := (int_smul_eq_zsmul (inferInstance : Module ℤ (relativeHomology ℤ ℤ (localPair A 0) d)) _ _).symm.trans hk
  rw [← hk']
  have h := DLinearSign.action ℤ _ _ _ b c a 1 1 u v hu hv
  rw [Units.val_one,one_mul,one_mul] at h
  simp only [cast_eq]
  rw [map_zsmul,map_zsmul,h,map_zsmul,map_zsmul,hφ _ hu,hψ _ hv]
  change k • (1 : R) = k • (sign f • (1 : R))
  simp only [zsmul_eq_mul,hsign,mul_one]

end LocalOrientation

section DualComparison
open LinearSignSpec LocalSystems
attribute [-instance] AddCommGroup.toIntModule
variable {Y : Type w} [TopologicalSpace Y]
  {U : VBundle ℝ X} {W : VBundle ℝ Y}
  {x : X} {y : Y}
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (i : U.E x ≃+ (M →ₗ[K] K)) (j : W.E y ≃+ (N →ₗ[K] K))
  (hi : ∀ (t : ℝ) v, i (t • v) = (RCLike.ofReal t : K) • i v)
  (hj : ∀ (t : ℝ) v, j (t • v) = (RCLike.ofReal t : K) • j v)
  (e : M ≃ₗ[K] N)

def dualTransport (hi : ∀ (t : ℝ) v, i (t • v) = (RCLike.ofReal t : K) • i v)
    (hj : ∀ (t : ℝ) v, j (t • v) = (RCLike.ofReal t : K) • j v) :
    U.E x ≃L[ℝ] W.E y :=
  LinearEquiv.toContinuousLinearEquiv {
    toAddEquiv := (i.trans (e.arrowCongr (LinearEquiv.refl K K)).toAddEquiv).trans j.symm
    map_smul' := by
      intro t v
      apply j.injective
      change j (j.symm ((e.arrowCongr (LinearEquiv.refl K K)) (i (t • v)))) =
        j (t • j.symm ((e.arrowCongr (LinearEquiv.refl K K)) (i v)))
      rw [j.apply_symm_apply,hj,j.apply_symm_apply,hi,map_smul] }

include hi hj in
lemma dualTransport_apply (v : U.E x) (z : N) :
    j (dualTransport i j e hi hj v) z = i v (e.symm z) := by
  change j (j.symm ((e.arrowCongr (LinearEquiv.refl K K)) (i v))) z = _
  rw [j.apply_symm_apply]
  rfl

variable {std : E d → K}

def NormalizedAt (hr : U.rank = d) (std : E d → K)
    (O : BOrientationSpec.Orientation U)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R)) : Prop :=
  ∃ (b : BOrientationSpec.Frame U x) (l : M →ₗ[K] K),
    l ≠ 0 ∧ (∀ z, i (b z) = std (hr ▸ z) • l) ∧
    ∀ g, Oriented ℤ b 1 g → φ.app ⟨x⟩ (O.fiber x g) = (1 : R)

lemma compare_normalized
    (hs : ScalarSign R std)
    (f : C(X,Y)) (a : ∀ p, U.E p ≃L[ℝ] W.E (f p))
    (j' : W.E (f x) ≃+ (N →ₗ[K] K))
    (ha : ∀ v z, j' (a x v) z = i v (e.symm z))
    (hu : U.rank = d) (hw : W.rank = d)
    (O : BOrientationSpec.Orientation U) (D : BOrientationSpec.Orientation W)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (ψ : D.system ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ R))
    (hn : NormalizedAt i hu std O φ) (hm : NormalizedAt j' hw std D ψ)
    (z : BOrientationSpec.H U x) :
    φ.app ⟨x⟩ (O.fiber x z) = ψ.app ⟨f x⟩ (D.fiber (f x)
      (ThomClassSpec.homologyMap U W f a (hu.trans hw.symm) x z)) := by
  obtain ⟨b,l,_,hb,hφ⟩ := hn
  obtain ⟨c,k,hk,hc,hψ⟩ := hm
  obtain ⟨v,hv⟩ : ∃ v, k v ≠ 0 := by
    by_contra! h
    exact hk (LinearMap.ext h)
  refine compare_frames hs hu hw (a x) b c
    ((φ.app ⟨x⟩).hom.comp (O.fiber x).toLinearMap)
    ((ψ.app ⟨f x⟩).hom.comp (D.fiber (f x)).toLinearMap)
    hφ hψ (fun w => j' w v) (l (e.symm v)) (k v) hv ?_ ?_ z
  · intro t
    rw [ha,hb]
    rfl
  · intro t
    rw [hc]
    rfl

end DualComparison

section Natural
open LocalSystems EulerSpec
attribute [-instance] AddCommGroup.toIntModule
variable {Y : Type w} [TopologicalSpace Y] (U : VBundle K Y)
  {std : E d → K} (D : DualData V R std) (C : DualData U R std)
  (f : C(Projective U,Projective V)) (e : ∀ p : Projective U, p.line.val ≃ₗ[K] (f p).line.val)

def dualMap (p : Projective U) : C.W.E p ≃L[ℝ] D.W.E (f p) :=
  dualTransport (C.identify p) (D.identify (f p)) (e p) (C.scalar p) (D.scalar (f p))

def LinePull : Prop :=
  ∀ (s : Set (Projective V)) (v : ∀ p : Projective V, p.line.val),
    ContinuousOn (fun p => (⟨p,v p⟩ : Tautological V)) s →
    ContinuousOn (fun p => (⟨p,(e p).symm (v (f p))⟩ : Tautological U)) (f ⁻¹' s)

lemma dualMap_cont (he : LinePull V U f e) :
    Continuous (fun z : C.W.Total => (⟨f z.1,dualMap V U D C f e z.1 z.2⟩ : D.W.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨s,v,hs,hz,hn,hv⟩ := taut_section V (f z.1)
  have hp : Continuous (fun z : C.W.Total => z.1) := FiberBundle.continuous_proj _ _
  have h := f.continuous.comp hp
  have ho := hs.preimage h
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hz)
  refine lift_by_evaluation V D h (fun z => v (f z.1)) (fun z => hn _)
    (fun z => dualMap V U D C f e z.1 z.2) ho
    (hv.comp h.continuousOn (fun _ h => h)) ?_
  refine (eval_continuousOn U C (f := fun z : C.W.Total => z.1)
    (fun z => (e z.1).symm (v (f z.1))) (fun z => z.2)
    ((he s v hv).comp hp.continuousOn (fun _ h => h)) continuousOn_id).congr ?_
  intro y _
  exact dualTransport_apply _ _ _ _ _ _ _

lemma image_transport (hs : ScalarSign R std)
    (he : LinePull V U f e) {v : H R (P V) d}
    (hv : IsImage D.φ (integralEuler D.W D.O D.pos) D.rank v) :
    IsImage C.φ (integralEuler C.W C.O C.pos) C.rank (hPullback R (TopCat.ofHom f) d v) := by
  refine image_of_bundle_map C.W C.O D.W D.O C.φ D.φ f
    (dualMap V U D C f e) (dualMap_cont V U D C f e he) C.pos D.pos C.rank D.rank ?_ hv
  intro x z
  exact compare_normalized (C.identify x) (e x)
    hs f (dualMap V U D C f e) (D.identify (f x))
    (dualTransport_apply _ _ _ _ _) C.rank D.rank C.O D.O C.φ D.φ
    (C.normalized x) (D.normalized (f x)) z

lemma euler_of_data (hs : ScalarSign R std)
    (D : DualData V R std) : ∃ v : H R (P V) d, Euler V std v := by
  obtain ⟨v,hv⟩ := dual_image V D
  refine ⟨v,⟨D⟩,?_⟩
  intro C
  have h := image_transport V V D C (ContinuousMap.id _) (fun p => LinearEquiv.refl K _)
    hs (fun _ _ h => h) hv
  change IsImage _ _ _ (hPullback R (𝟙 (P V)) d v) at h
  simp only [hPullback,op_id] at h
  erw [(CohomologyPairs.ordinaryCohomologyFunctor R R (d : ℤ)).map_id (Opposite.op (P V))] at h
  exact h

end Natural

section Pullback
variable {Y : Type w} [TopologicalSpace Y] (g : C(Y,X))

lemma baseChange_lines :
    LinePull V (V.pullback g) (baseChange V g).hom (fun p => LinearEquiv.refl K p.line.val) := by
  intro s v hv
  let f := (baseChange V g).hom
  let u := f ⁻¹' s
  have hc : Continuous (fun q : u => (⟨f q.val,v (f q.val)⟩ : Tautological V)) :=
    hv.comp_continuous (f.continuous.comp continuous_subtype_val) (fun q => q.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  refine continuous_subtype_val.prodMk ?_
  apply Bundles.Operations.into V g
  · exact (project (V.pullback g)).hom.continuous.comp continuous_subtype_val
  · exact ProjectiveDualExistence.underlying_cont.comp hc

theorem euler_pullback
    {std : E d → K} (hs : ScalarSign R std)
    {v : H R (P V) d} (hv : Euler V std v)
    {z : H R (P (V.pullback g)) d} (hz : Euler (V.pullback g) std z) :
    hPullback R (baseChange V g) d v = z := by
  obtain ⟨D⟩ := hv.1
  refine euler_unique (V.pullback g) ⟨hz.1,?_⟩ hz
  intro C
  exact image_transport V (V.pullback g) D C (baseChange V g).hom
    (fun p => LinearEquiv.refl K p.line.val) hs (baseChange_lines V g) (hv.2 D)

end Pullback

section FrameTest
open Bundle FiberBundle Topology Filter

/-- A map out of a bundle can be tested on local families of frames.
Invert the matrix of the frame in a trivialization at the point of interest. -/
lemma continuousAt_of_frame {Z : Type*} [TopologicalSpace Z] (W : VBundle ℝ X)
    (g : W.Total → Z) (v : ∀ x, E W.rank → W.E x) {s : Set X} (hs : IsOpen s)
    (hv : ∀ a, Continuous (fun x => (⟨x,v x a⟩ : W.Total)))
    (hb : ∀ x ∈ s, ∃ b : BOrientationSpec.Frame W x, ∀ a, b a = v x a)
    (hg : Continuous (fun p : X × E W.rank => g ⟨p.1, v p.1 p.2⟩))
    (p : W.Total) (hp : p.1 ∈ s) : ContinuousAt g p := by
  classical
  let e := trivializationAt W.F W.E p.1
  let u := s ∩ e.baseSet
  have hu : u ∈ 𝓝 p.1 :=
    inter_mem (hs.mem_nhds hp) (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  let b (x : X) (hx : x ∈ u) := (hb x hx.1).choose
  let l (x : X) (hx : x ∈ u) := (b x hx).trans (e.continuousLinearEquivAt ℝ x hx.2)
  let m (x : X) := if hx : x ∈ u then (l x hx).toContinuousLinearMap else 0
  have hm (x : X) (hx : x ∈ u) : m x = (l x hx).toContinuousLinearMap :=
    dite_eq_left hx
  have cm : ContinuousOn m u := by
    rw [continuousOn_clm_apply]
    intro a
    refine (e.continuousOn.comp (hv a).continuousOn (fun x hx => e.mem_source.mpr hx.2)).snd.congr ?_
    intro x hx
    change m x a = _
    rw [hm x hx]
    change (e (⟨x,b x hx a⟩ : W.Total)).2 = _
    rw [show b x hx a = v x a from (hb x hx.1).choose_spec a]
    rfl
  have ci : ContinuousAt ContinuousLinearMap.inverse (m p.1) := by
    rw [hm p.1 (mem_of_mem_nhds hu)]
    exact (contDiffAt_map_inverse (n := 1) _).continuousAt
  have cp : Continuous (fun q : W.Total => q.1) := continuous_proj _ _
  have ce : ContinuousAt e p := e.continuousAt (e.mem_source.mpr (mem_of_mem_nhds hu).2)
  have ct := ((ci.comp (cm.continuousAt hu)).comp (x := p) cp.continuousAt).clm_apply ce.snd
  apply (hg.continuousAt.comp (cp.continuousAt.prodMk ct)).congr
  filter_upwards [cp.continuousAt.preimage_mem_nhds hu] with q hq
  change q.1 ∈ u at hq
  simp only [Function.comp_apply,hm _ hq,ContinuousLinearMap.inverse_equiv]
  change g ⟨q.1,v q.1 ((l q.1 hq).symm (e q).2)⟩ = _
  rw [← show b q.1 hq _ = v q.1 _ from (hb q.1 hq.1).choose_spec _]
  have he : (e q).2 = l q.1 hq ((b q.1 hq).symm q.2) := by
    change _ = e.continuousLinearEquivAt ℝ q.1 hq.2 (b q.1 hq ((b q.1 hq).symm q.2))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [he,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]

end FrameTest

section LiftedCoordinates
open Bundles.Projective ProjectiveLiftEuler
attribute [-instance] AddCommGroup.toIntModule
variable {n : ℕ} {std : E d → K} (B : Model.{w} K R n d std)

lemma model_continuous {Z : Type*} [TopologicalSpace Z] (cstd : Continuous std)
    (g : B.W.Total → Z)
    (hg : ∀ i, Continuous (fun z : F K n × K => g ⟨z.1,B.coord i z.1 z.2⟩)) :
    Continuous g := by
  have cast_cont {a b : ℕ} (h : a = b) : Continuous (fun z : E a => (h ▸ z : E b)) := by
    subst b
    exact continuous_id
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := domain_cover p.1.down
  refine continuousAt_of_frame B.W g (fun x a => B.coord i x (std (B.rank ▸ a)))
    ((domain_open i).preimage continuous_uliftDown)
    (fun a => (B.cont i).comp (continuous_id.prodMk continuous_const)) ?_ ?_ p hi
  · intro x hx
    obtain ⟨b,hb,_⟩ := B.normalized i x hx
    exact ⟨b,hb⟩
  · exact (hg i).comp (continuous_fst.prodMk
      ((cstd.comp (cast_cont B.rank)).comp continuous_snd))

end LiftedCoordinates

section ModelComparison
open Bundles.Projective ProjectiveLiftEuler EulerSpec
attribute [-instance] AddCommGroup.toIntModule
variable {n : ℕ} {std : E d → K}
  (B : Model.{w} K R n d std) (D : DualData V R std)
  (f : C(F.{w} K n,Projective V))
  (e : ∀ p : F.{w} K n, p.down.space ≃ₗ[K] (f p).line.val)

lemma model_normalized (p : F.{w} K n) :
    NormalizedAt (B.identify p) B.rank std B.O B.φ := by
  obtain ⟨i,hi⟩ := domain_cover p.down
  obtain ⟨b,hb,hg⟩ := B.normalized i p hi
  let l : p.down.space →ₗ[K] K := (LinearMap.proj i.val).comp p.down.space.subtype
  refine ⟨b,l,?_,?_,hg⟩
  · obtain ⟨v,hv,h⟩ := hi
    intro hl
    exact h (LinearMap.congr_fun hl ⟨v,hv⟩)
  · intro z
    apply LinearMap.ext
    intro v
    rw [hb,B.formula]
    rfl

def modelMap (p : F.{w} K n) : B.W.E p ≃L[ℝ] D.W.E (f p) :=
  dualTransport (B.identify p) (D.identify (f p)) (e p) (B.scalar p) (D.scalar (f p))

/-- In the trivialization, coordinate functionals on the model are the
restrictions of the ambient coordinate functionals to the varying lines. -/
def ModelCoordinates (t : Chart V) [MemTrivializationAtlas t]
    (ht : ∀ p, (f p).base ∈ t.baseSet) : Prop :=
  ∀ i : Fin (n+1), ∃ j : Fin V.rank, ∀ (p : F K n) (v : (f p).line.val),
    ((e p).symm v).val i.val = coordinates V t (f p).base (ht p) v.val j

lemma continuous_coord (t : Chart V) [MemTrivializationAtlas t]
    (ht : ∀ p, (f p).base ∈ t.baseSet)
    (v : ∀ q : Projective V, q.line.val) {s : Set (Projective V)}
    (hv : ContinuousOn (fun q => (⟨q,v q⟩ : Tautological V)) s) (j : Fin V.rank) :
    ContinuousOn (fun p => coordinates V t (f p).base (ht p) (v (f p)).val j) (f ⁻¹' s) := by
  have hc : Continuous (fun q : f ⁻¹' s => (⟨f q.val,v (f q.val)⟩ : Tautological V)) :=
    hv.comp_continuous (f.continuous.comp continuous_subtype_val) (fun q => q.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_apply j).comp (to_std V t (fun q : f ⁻¹' s => ht q.val)
    (v := fun q => (v (f q.val)).val) (ProjectiveDualExistence.underlying_cont.comp hc))

lemma modelMap_cont (cstd : Continuous std)
    (t : Chart V) [MemTrivializationAtlas t]
    (ht : ∀ p, (f p).base ∈ t.baseSet) (he : ModelCoordinates V f e t ht) :
    Continuous (fun z : B.W.Total => (⟨f z.1,modelMap V B D f e z.1 z.2⟩ : D.W.Total)) := by
  apply model_continuous B cstd
  intro i
  obtain ⟨j,hj⟩ := he i
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨s,v,hs,ha,hn,hv⟩ := taut_section V (f a.1)
  have h : Continuous (fun z : F.{w} K n × K => f z.1) := f.continuous.comp continuous_fst
  have ho := hs.preimage h
  apply ContinuousOn.continuousAt _ (ho.mem_nhds ha)
  refine lift_by_evaluation V D h (fun z => v (f z.1)) (fun z => hn _)
    (fun z => modelMap V B D f e z.1 (B.coord i z.1 z.2)) ho
    (hv.comp h.continuousOn (fun _ h => h)) ?_
  refine (continuousOn_snd.mul ((continuous_coord V f t ht v hv j).comp continuousOn_fst
    (fun _ h => h))).congr ?_
  intro z _
  change D.identify (f z.1) (modelMap V B D f e z.1 (B.coord i z.1 z.2)) (v (f z.1)) = _
  rw [modelMap,dualTransport_apply,B.formula,hj]
  rfl

lemma model_restriction
    (hs : ScalarSign R std) (cstd : Continuous std)
    (t : Chart V) [MemTrivializationAtlas t]
    (ht : ∀ p, (f p).base ∈ t.baseSet) (he : ModelCoordinates V f e t ht)
    {v : H R (P V) d} (hv : IsImage D.φ (integralEuler D.W D.O D.pos) D.rank v) :
    LiftMatches B (hPullback R (TopCat.ofHom f) d v) := by
  refine image_of_bundle_map B.W B.O D.W D.O B.φ D.φ f
    (modelMap V B D f e) (modelMap_cont V B D f e cstd t ht he) B.pos D.pos B.rank D.rank ?_ hv
  intro p z
  exact compare_normalized (B.identify p) (e p)
    hs f (modelMap V B D f e) (D.identify (f p))
    (dualTransport_apply _ _ _ _ _) B.rank D.rank B.O D.O B.φ D.φ
    (model_normalized B p) (D.normalized (f p)) z

lemma lift_unique {v z : H R (TopCat.of (F.{w} K n)) d} (hv : LiftMatches B v)
    (hz : LiftMatches B z) : v = z := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler B.W B.O B.pos)
  have h := rep_unique (hv a ha) (hz a ha)
  exact transport_injective B.rank.symm h

end ModelComparison

section FibreCoordinates
open Bundles.Projective ProjectiveLiftEuler
variable {n r : ℕ}

def standardLift (K : Type) [RCLike K] (h : r = n+1) :
    Line K (Std K r) ≃ₜ F.{w} K n := by
  subst r
  exact (standardHomeo K n).trans Homeomorph.ulift.symm

lemma liftCoordinates (K : Type) [RCLike K] (h : r = n+1) :
    ∃ l : ∀ p : F.{w} K n, p.down.space ≃ₗ[K] ((standardLift K h).symm p).val,
      ∀ i : Fin (n+1), ∃ j : Fin r, ∀ p v, ((l p).symm v).val i.val = v.val j := by
  subst r
  refine ⟨fun p => restrictPad p.down,fun i => ⟨i,fun p v => ?_⟩⟩
  exact (restrictPad_apply p.down ((restrictPad p.down).symm v) i).symm.trans
    (congrArg (fun y => y.val i) ((restrictPad p.down).apply_symm_apply v))

abbrev fibreInclusion (hr : V.rank = n+1) (x : X) : TopCat.of (F.{w} K n) ⟶ P V :=
  fibreMap V (F := TopCat.of (F.{w} K n)) (standardLift K hr) x

lemma fibreCoordinates (hr : V.rank = n+1) (x : X) :
    let f := (fibreInclusion V hr x).hom
    let t := Bundles.Operations.tr V x
    ∃ (ht : ∀ p, (f p).base ∈ t.baseSet)
      (e : ∀ p : F.{w} K n, p.down.space ≃ₗ[K] (f p).line.val), ModelCoordinates V f e t ht := by
  intro f t
  let L := standardLift.{w} K hr
  let A := (linearCharts V t).1
  let y : t.baseSet := ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  let q (p : F.{w} K n) := A.choose.symm (y,L.symm p)
  have ht (p : F.{w} K n) : (f p).base ∈ t.baseSet := (q p).property
  have hc (p : F.{w} K n) : lineCoordinates V t (f p) (ht p) = L.symm p :=
    congrArg Prod.snd ((A.choose_spec (q p)).symm.trans (A.choose.apply_symm_apply _))
  let u (p : F.{w} K n) := (coordinates V t (f p).base (ht p)).ofSubmodules
    (f p).line.val (L.symm p).val (congrArg Subtype.val (hc p))
  obtain ⟨l,hl⟩ := liftCoordinates.{w} K hr
  refine ⟨ht,fun p => (l p).trans (u p).symm,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hl i
  exact ⟨j,fun p v => hj p (u p v)⟩

attribute [-instance] AddCommGroup.toIntModule in
/-- The dual Euler class on the projectivization restricts to the
normalized dual Euler class on every copy of the standard fiber. -/
theorem restrict_euler
    {std : E d → K} (hs : ScalarSign R std) (cstd : Continuous std)
    (hr : V.rank = n+1) (x : X)
    {v : H R (P V) d} (hv : Euler V std v)
    (B : Model.{w} K R n d std) {z : H R (TopCat.of (F.{w} K n)) d}
    (hz : LiftMatches B z) :
    hPullback R (fibreInclusion V hr x) d v = z := by
  obtain ⟨D⟩ := hv.1
  obtain ⟨ht,e,he⟩ := fibreCoordinates V hr x
  exact lift_unique B (model_restriction V B D (fibreInclusion V hr x).hom e
    hs cstd (Bundles.Operations.tr V x) ht he (hv.2 D)) hz

end FibreCoordinates

section Assembly
open Bundles.Projective ProjectiveLiftPowers ProjectiveLiftEuler P202.Cellular
variable {n : ℕ} {std : E d → K} {S : Type u} [CommRing S]

/-- Transfer the finite calculation to the universe of the base. The map
on representative values is either the identity or integral coefficient
change. This compares the restricted class before taking powers. -/
theorem basis_from_finite
    (hr : V.rank = n+1) (hs : ScalarSign R std) (cstd : Continuous std)
    {v : H R (P V) d} (hv : Euler V std v)
    (D : ProjectiveRingSpec.Data K R n d std)
    (z : H R (ProjectiveRingSpec.X K n) d) (hz : ProjectiveRingSpec.Matches D z)
    (a : R → S) (y : H S (P V) d) (b : H S (ProjectiveRingSpec.X K n) d)
    (hy : ∀ (x : X) f, Rep (hPullback R (fibreInclusion V hr x) d v) f →
      Rep (hPullback S (fibreInclusion V hr x) d y) (fun s => a (f s)))
    (hb : ∀ f, Rep z f → Rep b (fun s => a (f s)))
    (μ : NaturalCohomologyRing.{u,0} S) (hp : PowerBasis μ b (n+1))
    (ν : NaturalCohomologyRing.{u,w} S) : BasisLaw V (project V) ν y := by
  obtain ⟨cw,l,_⟩ := ProjectiveRing.cells K
  letI : CWStructure (Lines K n) := cw n
  letI : Finite (Σ j, Cell (Lines K n) j) := Finite.of_equiv _ (l n).symm
  obtain ⟨cw',fin⟩ := ProjectiveLiftPowers.cells.{w} (Lines K n)
  letI : CWStructure (F.{w} K n) := cw'
  letI : Finite (Σ j, Cell (F.{w} K n) j) := fin
  obtain ⟨e,he,_⟩ := ProjectiveLiftPowers.transport.{0,w} R (Lines K n) d
  obtain ⟨B,hB⟩ := ProjectiveLiftEuler.transport.{w} D z hz e he
  obtain ⟨u,hu,hu'⟩ := ProjectiveLiftPowers.transport.{u,w} S (Lines K n) d
  refine basis_of_model V (F := TopCat.of (F.{w} K n)) (standardLift K hr) ν y (u b) ?_ ?_
  · rw [hr]
    exact hu' μ ν b _ hp
  intro x
  have h := hy x
  rw [restrict_euler V hs cstd hr x hv B hB] at h
  obtain ⟨f,hf⟩ := rep_exists z
  exact rep_unique (h _ (he z _ hf)) (hu b _ (hb f hf))

theorem formula_from_euler (sign : (-1 : R)^d = 1)
    (hs : ScalarSign R std) (hD : Nonempty (DualData V R std))
    (basis : ∀ v : H R (P V) d, Euler V std v →
      ∀ μ : NaturalCohomologyRing.{0,w} R, BasisLaw V (project V) μ v) :
    Formula V R std := by
  obtain ⟨D⟩ := hD
  obtain ⟨v,hv⟩ := euler_of_data V hs D
  refine formula_of_basis V std sign (project V) (fun _ => rfl) v hv (basis v hv) ?_
  intro Y _ g q hq z hz
  exact ⟨baseChange V g,baseChange_square V g q hq,euler_pullback V g hs hv hz⟩

end Assembly

section Results
open Bundles.Projective

/-- The real generator on the standard fiber is the variable in its
truncated polynomial ring. -/
lemma real_basis (W : VBundle ℝ X) (v : H (ZMod 2) (P W) 1)
    (hv : Euler W (fun z => z 0) v) (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) :
    BasisLaw W (project W) ν v := by
  cases hr : W.rank with
  | zero => exact basis_zero W hr ν v
  | succ n =>
    let μ := Classical.choice (P202.CupProduct.cohomologyRing.{0,0} (ZMod 2))
    letI := (μ.ring (ProjectiveRingSpec.X ℝ n)).gradedRing
    letI := (μ.ring (ProjectiveRingSpec.X ℝ n)).algebra
    obtain ⟨z,a,_,ha,hz,_⟩ := ProjectiveRing.realEulerPower μ n
    obtain ⟨D⟩ := (ProjectiveRing.realEuler n).1
    refine basis_from_finite W hr real_scalarSign
      ProjectiveDualExistence.realStd.toContinuousLinearEquiv.continuous hv D z (hz D)
      id v z (fun _ _ h => h) (fun _ h => h) μ ?_ ν
    unfold ProjectiveLiftPowers.PowerBasis
    rw [← ha]
    exact power_expansion _ (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow (n+1))
      a.toRingEquiv (fun r y => map_smul a r y)

/-- The complex calculation applies to every coefficient ring, including
the integral case by the identity change of coefficients. -/
lemma complex_basis (W : VBundle ℂ X) {S : Type u} [CommRing S]
    (v : H ℤ (P W) 2) (hv : Euler W (fun z => (z 0 : ℂ) + Complex.I * z 1) v)
    (y : H S (P W) 2) (hy : ∀ f, Rep v f → Rep y (fun s => (f s : S)))
    (ν : NaturalCohomologyRing.{u,w} S) : BasisLaw W (project W) ν y := by
  cases hr : W.rank with
  | zero => exact basis_zero W hr ν y
  | succ n =>
    let μ := Classical.choice (P202.CupProduct.cohomologyRing.{0,0} ℤ)
    let ρ := Classical.choice (P202.CupProduct.cohomologyRing.{u,0} S)
    let e := complexEquiv n
    have he : ProjectiveRingSpec.ComplexMap n e := fun p => line_span p
    obtain ⟨z,_,hg,_,_,hp⟩ := ProjectiveRing.complex μ n e he
    obtain ⟨D⟩ := (ProjectiveRing.complexEuler n).1
    have hz := (ProjectiveRing.complexEuler n).2 D z e he (μ.ring _) hg
    obtain ⟨b,hb,hpow⟩ := ProjectiveRing.coefficients n z (μ.ring _) hp S (ρ.ring _)
    exact basis_from_finite W hr complex_scalarSign
      ProjectiveDualExistence.complexStd.toContinuousLinearEquiv.continuous hv D z hz
      (fun k : ℤ => (k : S)) y b (fun x => change_pullback (fibreInclusion W hr x) hy)
      hb ρ hpow ν

/-- The real projective bundle formula, with the mod-two Euler class of the dual line. -/
theorem real : realType.{w} := by
  intro X _ W
  exact formula_from_euler W (by decide) real_scalarSign
    (ProjectiveDualExistence.real X W (taut_section W)) (real_basis W)

/-- The integral projective bundle formula for complex bundles with the
complex orientation on the realification of the dual tautological line. -/
theorem complex : complexType.{w} := by
  intro X _ W
  refine formula_from_euler W (by norm_num) complex_scalarSign
    (ProjectiveDualExistence.complex X W (taut_section W)) ?_
  intro v hv
  exact complex_basis W v hv v (fun f h => by simpa only [Int.cast_id] using h)

/-- Changing the coefficients of the integral Euler class preserves the
module basis over any commutative coefficient ring. -/
theorem change : changeType.{u,w} := by
  intro X _ W S _
  obtain ⟨D⟩ := ProjectiveDualExistence.complex X W (taut_section W)
  obtain ⟨v,hv⟩ := euler_of_data W complex_scalarSign D
  obtain ⟨y,hy⟩ := change_exists S v
  exact ⟨project W,fun _ => rfl,v,y,hv,hy,complex_basis W v hv y hy⟩

end Results

end JointTopology.ProjectiveFormula
