import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_1
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReductions
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassLimit

noncomputable section
set_option linter.style.haveILetI false
namespace JointTopology.Bundles.UniversalRings
open MvPolynomial

/-- Remove the first generator from a polynomial presentation when the
restriction is onto and has exactly the multiples of that generator as kernel. -/
lemma removeFirst {R A D : Type} [CommRing R] [Ring A] [Ring D] [Algebra R A] [Algebra R D]
    {n : ℕ} (e : MvPolynomial (Fin (n+1)) R ≃ₐ[R] A) (f : A →ₐ[R] D)
    (onto : Function.Surjective f)
    (ker : ∀ a, f a = 0 ↔ ∃ b, b * e (X 0) = a) :
    f (e (X 0)) = 0 ∧
    ∃ g : MvPolynomial (Fin n) R ≃ₐ[R] D, ∀ i, g (X i) = f (e (X i.succ)) := by
  have h := (ker _).mpr ⟨1, one_mul _⟩
  refine ⟨h, ?_⟩
  let E := (finSuccEquiv R n).symm.trans e
  let F := f.comp E.toAlgHom
  let g := F.comp Polynomial.CAlgHom
  have hx : E Polynomial.X = e (X 0) := by
    change e ((finSuccEquiv R n).symm _) = _
    rw [← finSuccEquiv_X_zero (R := R) (n := n), AlgEquiv.symm_apply_apply]
  have hz : F Polynomial.X = 0 := by change f (E _) = 0; rw [hx,h]
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b,hb⟩ := (ker (E (Polynomial.C a))).mp ha
    obtain ⟨p,rfl⟩ := E.surjective b
    rw [← hx, ← map_mul] at hb
    have eq := congrArg Polynomial.constantCoeff (E.injective hb)
    simpa using eq.symm
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨p,rfl⟩ := E.surjective x
    change ∃ a, g a = F p
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,rfl⟩
    | add p q hp hq =>
      obtain ⟨a,rfl'⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b, by rw [map_add,map_add,rfl',hb]⟩
    | monomial k a _ => exact ⟨0, by rw [map_zero,map_mul,map_pow,hz,zero_pow (by omega),mul_zero]⟩
  refine ⟨AlgEquiv.ofBijective g ⟨hi,hs⟩, fun i => ?_⟩
  change f (e ((finSuccEquiv R n).symm (Polynomial.C (X i)))) = _
  rw [← finSuccEquiv_X_succ, AlgEquiv.symm_apply_apply]

open CategoryTheory P202Specs.CupProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable {R : Type} [CommRing R] {Y Z : TopCat.{0}}
  (μ : NaturalCohomologyRing.{0,0} R) (p : Y ⟶ Z)

lemma pullComponent (a : HStar R Z) (k : ℕ) :
    (μ.pullback p a) k = hPullback R p k (a k) := by
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ha, hb]
  | of i a =>
    rw [μ.pullback_homogeneous]
    by_cases h : k = i
    · subst k
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne i k _ h, DirectSum.of_eq_of_ne i k _ h, map_zero]

lemma pullOnto (h : ∀ k, Function.Surjective (hPullback R p k)) :
    Function.Surjective (μ.pullback p) := by
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  intro a
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | of i a =>
    obtain ⟨x,rfl⟩ := h i a
    exact ⟨_,μ.pullback_homogeneous p i x⟩

lemma pullKernel (w : H R Z 1) (hw : hPullback R p 1 w = 0)
    (low : Function.Injective (hPullback R p 0))
    (pos : ∀ k (x : H R Z (k+1)), hPullback R p (k+1) x = 0 →
      ∃ b, (μ.ring Z).product k 1 b w = x) :
    letI := (μ.ring Z).gradedRing
    ∀ a, μ.pullback p a = 0 ↔ ∃ b, b * DirectSum.of _ 1 w = a := by
  classical
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  intro a
  constructor
  · intro ha
    have each (k : ℕ) : ∃ b : HStar R Z, b * DirectSum.of _ 1 w = DirectSum.of _ k (a k) := by
      have hz : hPullback R p k (a k) = 0 := by rw [← pullComponent μ, ha]; rfl
      cases k with
      | zero =>
        have hh := low (hz.trans (map_zero _).symm)
        exact ⟨0,by rw [zero_mul,hh,map_zero]⟩
      | succ k =>
        obtain ⟨x,hx⟩ := pos k _ hz
        exact ⟨DirectSum.of _ k x,by rw [DirectSum.of_mul_of, (μ.ring Z).product_eq, hx]⟩
    choose b hb using each
    refine ⟨∑ k ∈ a.support, b k, ?_⟩
    rw [Finset.sum_mul]
    simp_rw [hb]
    exact DirectSum.sum_support_of a
  · rintro ⟨b,rfl⟩
    rw [map_mul,μ.pullback_homogeneous,hw,map_zero,mul_zero]

end

namespace Cover
open P202Specs.CohomologyPairs P202.CupProduct
local notation "F" => ZMod 2
variable {Y Z : TopCat.{0}} (p : Y ⟶ Z) (u : Cochain F Y 0)
local notation "d" => delta F
local notation "P" => P202Specs.CupProduct.pullback F p
local notation "v" => cocycleValue F

/-- In a labelling of the two sheets by 0 and 1, write a cochain uniquely
as a pullback plus a pullback cupped with the label of the last vertex. -/
def splitMap (k : ℕ) (a : Cochain F Z k × Cochain F Z k) :=
  P k a.1 + cup F Y k 0 (P k a.2) u

lemma deltaPull (k : ℕ) (a : Cochain F Z k) :
    d Y k (P k a) = P (k+1) (d Z k a) := by
  apply LinearMap.ext
  intro c
  exact congrArg a (ConcreteCategory.congr_hom
    ((P202Specs.SingularChains.chainMap F F p).comm (k+1) k).symm c)

lemma differential (w : Cochain F Z 1) (hu : d Y 0 u = P 1 w)
    (k : ℕ) (a b : Cochain F Z k) :
    d Y k (splitMap p u k (a,b)) =
      splitMap p u (k+1) (d Z k a + cup F Z k 1 b w, d Z k b) := by
  have sign (x : Cochain F Y (k+1)) : (-1 : ℤ)^k • x = x := by
    rw [← Int.cast_smul_eq_zsmul F, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : F) = 1 by decide, one_pow, one_smul]
  unfold splitMap
  dsimp only
  have h := cup_leibniz F Y k 0 (P k b) u
  change d Y k (cup F Y k 0 (P k b) u) = cup F Y (k+1) 0 (d Y k (P k b)) u + (-1 : ℤ)^k • cup F Y k 1 (P k b) (d Y 0 u) at h
  rw [map_add,deltaPull,h,hu,deltaPull,sign,map_add,cup_natural,add_comm (cup F Y (k+1) 0 _ u)]
  exact (add_assoc _ _ _).symm

variable (hs : ∀ k, Function.Bijective (splitMap p u k))
include hs

lemma pullInjective (k : ℕ) : Function.Injective (P k) := by
  intro a b h
  exact congrArg Prod.fst ((hs k).1 (a₁ := (a,0)) (a₂ := (b,0)) (by
    simp [splitMap,h]))

lemma pullLow : Function.Injective (hPullback F p 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := classMap_surjective F Z 0 x
  unfold classMap at *
  rw [hPullback_homologyπ] at hx
  have hz := (homologyπ_eq_zero_iff_zero F Y _).mp hx
  have he := cocycleValue_pullback F p 0 a
  rw [hz,cocycleValue_zero] at he
  have ha := cocycleValue_injective F Z 0
    ((pullInjective p u hs 0) (he.symm.trans (by rw [cocycleValue_zero,map_zero] :
      (0 : Cochain F Y 0) = P 0 (v Z 0 0))))
  rw [ha,map_zero]

variable (μ : NaturalCohomologyRing.{0,0} F)
  (w : (ordinaryCochains F F Z).cycles (1 : ℤ))
  (hu : d Y 0 u = P202Specs.CupProduct.pullback F p 1 (v Z 1 w))
include hu

lemma pullPos (k : ℕ) (x : H F Z (k+1)) (hx : hPullback F p (k+1) x = 0) :
    ∃ b, (μ.ring Z).product k 1 b (classMap F Z 1 w) = x := by
  obtain ⟨a,rfl⟩ := classMap_surjective F Z (k+1) x
  unfold classMap at *
  rw [hPullback_homologyπ, homologyπ_eq_zero_iff_positive] at hx
  obtain ⟨t,ht⟩ := hx
  rw [cocycleValue_pullback] at ht
  obtain ⟨⟨b,c⟩,htc⟩ := (hs k).2 t
  rw [← htc] at ht
  have ht2 := (differential p u (v Z 1 w) hu k b c).symm.trans ht
  have eq := (hs (k+1)).1 (ht2.trans (show P (k+1) (v Z (k+1) a) =
    splitMap p u (k+1) (v Z (k+1) a,0) by simp [splitMap]))
  obtain ⟨he,hc⟩ := Prod.mk.inj eq
  let z := cycleOfCochain F Z k c hc
  obtain ⟨r,hr,hm⟩ := (μ.ring Z).represents k 1 z w
  refine ⟨_,hm.trans ?_⟩
  symm
  rw [← sub_eq_zero,← map_sub,homologyπ_eq_zero_iff_positive]
  refine ⟨b,?_⟩
  rw [cocycleValue_sub,hr,← he]
  simp [z]

/-- A cocycle upstairs has a closed second component. Its product with
the cover class is exact, so regularity forces that component to be exact. -/
lemma obstruction (reg : ∀ k b, (μ.ring Z).product k 1 b (classMap F Z 1 w) = 0 → b = 0)
    (k : ℕ) (a b : Cochain F Z k) (h : d Y k (splitMap p u k (a,b)) = 0) :
    ∃ z : (ordinaryCochains F F Z).cycles (k : ℤ), v Z k z = b ∧ classMap F Z k z = 0 := by
  have eq := (hs (k+1)).1 (((differential p u (v Z 1 w) hu k a b).symm.trans h).trans
    (show (0 : Cochain F Y (k+1)) = splitMap p u (k+1) (0,0) by simp [splitMap]))
  obtain ⟨he,hb⟩ := Prod.mk.inj eq
  let z := cycleOfCochain F Z k b hb
  refine ⟨z,cocycleValue_cycleOfCochain ..,reg k _ ?_⟩
  obtain ⟨r,hr,hm⟩ := (μ.ring Z).represents k 1 z w
  refine hm.trans ((homologyπ_eq_zero_iff_positive F Z k r).mpr ⟨-a,?_⟩)
  rw [hr, map_neg, show v Z k z = b from cocycleValue_cycleOfCochain ..]
  exact neg_eq_of_add_eq_zero_right he

omit hu in
lemma descend (k : ℕ) (y : (ordinaryCochains F F Y).cycles (k : ℤ))
    (a : Cochain F Z k) (h : v Y k y = P k a) :
    ∃ x, hPullback F p k x = classMap F Y k y := by
  have ha : d Z k a = 0 := by
    apply pullInjective p u hs
    rw [← deltaPull,← h,cocycleValue_delta,map_zero]
  refine ⟨classMap F Z k (cycleOfCochain F Z k a ha),?_⟩
  unfold classMap
  rw [hPullback_homologyπ]
  apply congrArg _
  apply cocycleValue_injective F Y k
  rw [cocycleValue_pullback,cocycleValue_cycleOfCochain,h]

lemma onto (reg : ∀ k b, (μ.ring Z).product k 1 b (classMap F Z 1 w) = 0 → b = 0)
    (k : ℕ) : Function.Surjective (hPullback F p k) := by
  intro x
  obtain ⟨y,rfl⟩ := classMap_surjective F Y k x
  obtain ⟨⟨a,b⟩,he⟩ := (hs k).2 (v Y k y)
  obtain ⟨z,hz,h0⟩ := obstruction p u hs μ w hu reg k a b (he.symm ▸
    cocycleValue_delta F Y k y)
  cases k with
  | zero =>
    have hb := (homologyπ_eq_zero_iff_zero F Z z).mp h0
    rw [hb,cocycleValue_zero] at hz
    exact descend p u hs 0 y a (by rw [← he,← hz]; simp [splitMap])
  | succ k =>
    obtain ⟨t,ht⟩ := (homologyπ_eq_zero_iff_positive F Z k z).mp h0
    let s := splitMap p u k (0,t)
    have dd : d Y (k+1) (d Y k s) = 0 := DFunLike.congr_fun (delta_squared F Y k) s
    let r := cycleOfCochain F Y (k+1) (d Y k s) dd
    have hr : classMap F Y (k+1) r = 0 :=
      (homologyπ_eq_zero_iff_positive F Y k r).mpr ⟨s,(cocycleValue_cycleOfCochain ..).symm⟩
    rw [← sub_zero (classMap F Y _ y),← hr,← map_sub]
    apply descend p u hs _ _ (a - cup F Z k 1 t (v Z 1 w))
    rw [cocycleValue_sub,← he,show v Y (k+1) r = d Y k s from cocycleValue_cycleOfCochain ..]
    unfold s
    rw [differential p u (v Z 1 w) hu,ht,hz]
    simp [splitMap]

omit hs hu
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202.AlexanderWhitney
open P202Specs.HurewiczOne P202.HurewiczOne

def TwoLifts : Prop :=
  ∀ k (s : Simplex Z k), ∃ a b : Simplex Y k,
    postSimplex p k a = s ∧ postSimplex p k b = s ∧
    (∀ t, simplexEquiv Y k a t ≠ simplexEquiv Y k b t) ∧
    ∀ c, postSimplex p k c = s → c = a ∨ c = b

def readC {X : TopCat.{0}} {k} (a : Cochain F X k) (s : Simplex X k) :=
  a (Finsupp.single s 1)

def writeC {X : TopCat.{0}} {k} (a : Simplex X k → F) : Cochain F X k :=
  Finsupp.llift F F F _ a

@[simp] lemma read_write {X : TopCat.{0}} {k} (a : Simplex X k → F) (s) :
    readC (writeC a) s = a s := by simp [readC,writeC,Finsupp.llift_apply,Finsupp.lift_apply]

lemma read_ext {X : TopCat.{0}} {k} {a b : Cochain F X k}
    (h : ∀ s, readC a s = readC b s) : a = b := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F (Chains F X k)).ext
  exact h

lemma read_pull {k} (a : Cochain F Z k) (s : Simplex Y k) :
    readC (P k a) s = readC a (postSimplex p k s) := by
  change a (((chainMap F F p).f k).hom _) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

lemma read_split {k} (a b : Cochain F Z k) (s : Simplex Y k) :
    readC (splitMap p u k (a,b)) s =
      readC a (postSimplex p k s) + readC b (postSimplex p k s) *
        readC u (interval s k 0 le_rfl) := by
  rw [← read_pull,← read_pull]
  simp only [readC,splitMap,LinearMap.add_apply]
  apply congrArg (_ + ·)
  exact (cup_single F Y k 0 (P k b) u s 1).trans ((one_mul _).trans
    (congrArg (fun t => P k b (Finsupp.single t 1) * u (Finsupp.single (interval s k 0 le_rfl) 1)) (interval_self s)))

def Labels : Prop := ∀ a b : Simplex Y 0, postSimplex p 0 a = postSimplex p 0 b →
  a ≠ b → readC u a ≠ readC u b

lemma labelsExist (h : TwoLifts p) : ∃ u, Labels p u := by
  classical
  choose a b ha hb hd he using h 0
  refine ⟨writeC (fun x => if x = a (postSimplex p 0 x) then 0 else 1), ?_⟩
  intro x y eq ne
  rw [read_write,read_write,eq]
  split_ifs with i j j
  · exact (ne (i.trans j.symm)).elim
  · exact zero_ne_one
  · exact one_ne_zero
  · exact (ne (((he _ x eq).resolve_left i).trans ((he _ y rfl).resolve_left j).symm)).elim

lemma components (h : TwoLifts p) (l : Labels p u) (k : ℕ) (c : Cochain F Y k)
    (s : Simplex Z k) :
    ∃! z : F × F, ∀ a, postSimplex p k a = s →
      z.1 + z.2 * readC u (interval a k 0 le_rfl) = readC c a := by
  obtain ⟨a,b,ha,hb,hd,he⟩ := h k s
  have ne := l (interval a k 0 le_rfl) (interval b k 0 le_rfl)
    (by rw [post_interval,post_interval,ha,hb]) (by
      intro eq
      have e := congrArg (fun x => simplexEquiv Y 0 x (Convexity.StdSimplex.single 0)) eq
      rw [interval_continuous,interval_continuous] at e
      exact hd _ e)
  have solve : ∀ i j x y : F, i ≠ j →
      ∃! z : F × F, z.1 + z.2 * i = x ∧ z.1 + z.2 * j = y := by
    intro i j x y hij
    have casesF : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases casesF i with rfl|rfl <;> rcases casesF j with rfl|rfl
    · contradiction
    · refine ⟨(x,y-x),by simp,?_⟩
      rintro ⟨r,t⟩ hrt
      simp at hrt
      obtain ⟨rfl,rfl⟩ := hrt
      simp
    · refine ⟨(y,x-y),by simp,?_⟩
      rintro ⟨r,t⟩ hrt
      simp at hrt
      obtain ⟨h1,h2⟩ := hrt
      subst y x
      simp
    · contradiction
  obtain ⟨z,hz,hu'⟩ := solve _ _ (readC c a) (readC c b) ne
  refine ⟨z,?_,fun t ht => hu' t ⟨ht a ha,ht b hb⟩⟩
  intro t ht
  rcases he t ht with rfl|rfl
  · exact hz.1
  · exact hz.2

lemma splitBij (h : TwoLifts p) (l : Labels p u) (k : ℕ) :
    Function.Bijective (splitMap p u k) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,e⟩ eq
    have he (s : Simplex Z k) : (readC a s,readC b s) = (readC c s,readC e s) := by
      apply (components p u h l k (splitMap p u k (c,e)) s).unique
      · intro t ht
        rw [← eq,read_split,ht]
      · intro t ht
        rw [read_split,ht]
    exact Prod.ext (read_ext fun s => (Prod.mk.inj (he s)).1)
      (read_ext fun s => (Prod.mk.inj (he s)).2)
  · intro c
    choose z hz using fun s => (components p u h l k c s).exists
    refine ⟨(writeC (fun s => (z s).1),writeC (fun s => (z s).2)),read_ext fun t => ?_⟩
    rw [read_split,read_write,read_write]
    exact hz _ t rfl
end Cover
end JointTopology.Bundles.UniversalRings
end

noncomputable section
namespace JointTopology.Bundles.UniversalRings.Cover
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs P202.CupProduct
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202.AlexanderWhitney
open P202Specs.HurewiczOne P202.HurewiczOne
local notation "F" => ZMod 2
variable {Y Z : TopCat.{0}} (p : Y ⟶ Z) (u : Cochain F Y 0)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma deltaEdge (s : Simplex Y 1) :
    readC (delta F Y 0 u) s = readC u (face 0 s) - readC u (face 1 s) := by
  change u (P202Specs.SingularChains.boundary F F Y 0 (Finsupp.single s 1)) = _
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_two]
  simp [readC,sub_eq_add_neg]

lemma descends (h : TwoLifts p) (l : Labels p u) :
    ∃ w : Cochain F Z 1, delta F Y 0 u = P202Specs.CupProduct.pullback F p 1 w := by
  choose a b ha hb hd he using h 1
  refine ⟨writeC (fun s => readC (delta F Y 0 u) (a s)),read_ext fun t => ?_⟩
  rw [read_pull,read_write]
  generalize ht : postSimplex p 1 t = s
  rcases he s t ht with rfl|rfl
  · rfl
  have ne (i : Fin 2) : readC u (face i (a s)) ≠ readC u (face i (b s)) := by
    apply l
    · rw [post_face,post_face,ha,hb]
    intro e
    apply hd s (faceInclusion i (Convexity.StdSimplex.single 0))
    have eq := congrArg (fun x => simplexEquiv Y 0 x (Convexity.StdSimplex.single 0)) e
    rw [P202.SingularChains.simplexEquiv_face,P202.SingularChains.simplexEquiv_face] at eq
    exact eq
  rw [deltaEdge,deltaEdge]
  exact (show ∀ a b c d : F, a ≠ b → c ≠ d → b-d = a-c by decide) _ _ _ _ (ne 0) (ne 1)

lemma connected [PathConnectedSpace Y] (hc : delta F Y 0 u = 0) (a b : Simplex Y 0) :
    readC u a = readC u b := by
  let pt (s : Simplex Y 0) := simplexEquiv Y 0 s (Convexity.StdSimplex.single 0)
  have eq (s : Simplex Y 0) : pointSimplex (pt s) = s := by
    apply (simplexEquiv Y 0).injective
    rw [simplexEquiv_point]
    ext t
    rw [show t = Convexity.StdSimplex.single 0 from Subsingleton.elim ..]
    rfl
  obtain ⟨γ⟩ := PathConnectedSpace.joined (pt b) (pt a)
  have e := deltaEdge u (pathSimplex γ)
  rw [hc,face_path_zero,face_path_one,eq,eq] at e
  exact sub_eq_zero.mp e.symm

lemma nonzero [PathConnectedSpace Y] (h : TwoLifts p) (l : Labels p u) :
    ∃ w : (ordinaryCochains F F Z).cycles (1 : ℤ),
      delta F Y 0 u = P202Specs.CupProduct.pullback F p 1 (cocycleValue F Z 1 w) ∧ classMap F Z 1 w ≠ 0 := by
  obtain ⟨a,ha⟩ := descends p u h l
  have hd : delta F Z 1 a = 0 := by
    apply pullInjective p u (splitBij p u h l)
    rw [← deltaPull,← ha,map_zero]
    exact DFunLike.congr_fun (delta_squared F Y 0) u
  let w := cycleOfCochain F Z 1 a hd
  have hv : cocycleValue F Z 1 w = a := cocycleValue_cycleOfCochain ..
  refine ⟨w,by rw [hv,ha],fun hz => ?_⟩
  obtain ⟨t,ht⟩ := (homologyπ_eq_zero_iff_positive F Z 0 w).mp hz
  have hc : delta F Y 0 (u - P202Specs.CupProduct.pullback F p 0 t) = 0 := by
    rw [map_sub,deltaPull,ha,ht,hv,sub_self]
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨i,j,hi,hj,hij,_⟩ := h 0 (pointSimplex (p y))
  have ne := l i j (hi.trans hj.symm) (by intro e; subst j; exact hij (.single 0) rfl)
  have e := connected _ hc i j
  change readC u i - readC (P202Specs.CupProduct.pullback F p 0 t) i = readC u j - readC (P202Specs.CupProduct.pullback F p 0 t) j at e
  rw [read_pull,read_pull,hi,hj] at e
  exact ne (sub_left_inj.mp e)
end JointTopology.Bundles.UniversalRings.Cover
end

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs P202.CupProduct
open MvPolynomial
local notation "F" => ZMod 2
variable {Y Z : TopCat.{0}} (μ : NaturalCohomologyRing.{0,0} F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

def piece (Z : TopCat.{0}) (k : ℕ) : HStar F Z →+ HStar F Z :=
  (DirectSum.of _ k).comp (DFinsupp.evalAddMonoidHom k)

lemma samePiece (k : ℕ) (a : H F Z k) :
    piece Z k (DirectSum.of _ k a) = DirectSum.of _ k a :=
  congrArg (DirectSum.of _ k) (DirectSum.of_eq_same k a)

lemma otherPiece {i j : ℕ} (a : H F Z i) (h : j ≠ i) :
    piece Z j (DirectSum.of _ i a) = 0 := by
  change DirectSum.of _ j ((DirectSum.of (H F Z) i a) j) = 0
  rw [DirectSum.of_eq_of_ne i j a h,map_zero]

lemma lowProduct {i : ℕ} (x : HStar F Z) (a : H F Z (i+1)) :
    letI := (μ.ring Z).gradedRing
    piece Z 0 (x * DirectSum.of _ (i+1) a) = 0 ∧
    piece Z 1 (x * DirectSum.of _ (i+1) a) =
      if i = 0 then piece Z 0 x * DirectSum.of _ (i+1) a else 0 := by
  letI := (μ.ring Z).gradedRing
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul,map_add,map_add,hx.1,hy.1,hx.2,hy.2,map_add,add_mul]
    split <;> simp
  | of j b =>
    constructor
    · rw [DirectSum.of_mul_of, otherPiece _ (by omega)]
    split
    · subst i
      by_cases hj : j = 0
      · subst j
        rw [samePiece,DirectSum.of_mul_of]
        exact samePiece _ _
      · rw [otherPiece b (Ne.symm hj),zero_mul,DirectSum.of_mul_of,otherPiece _ (by omega)]
    · rw [DirectSum.of_mul_of,otherPiece _ (by omega)]

lemma sumCases {x y t : HStar F Z} (a : x = 0 ∨ x = t) (b : y = 0 ∨ y = t) :
    x+y = 0 ∨ x+y = t := by
  have eq : t+t = 0 := by
    have h : (1+1 : F) = 0 := by decide
    simpa [add_smul] using congrArg (fun r : F => r • t) h
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all

/-- Over the two-element field there is only one nonzero degree-one
class in the indicated polynomial presentation. -/
lemma uniqueFirst {n : ℕ} (w : H F Z 1) (hw : w ≠ 0) :
    letI := (μ.ring Z).gradedRing
    letI := (μ.ring Z).algebra
    ∀ (e : MvPolynomial (Fin (n+1)) F ≃ₐ[F] HStar F Z),
      (∀ i, ∃ a : H F Z (i.val+1), e (X i) = DirectSum.of _ _ a) →
        DirectSum.of _ 1 w = e (X 0) := by
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  intro e he
  have casesP (q : MvPolynomial (Fin (n+1)) F) :
      (piece Z 0 (e q) = 0 ∨ piece Z 0 (e q) = 1) ∧
      (piece Z 1 (e q) = 0 ∨ piece Z 1 (e q) = e (X 0)) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) a with rfl|rfl
      · simp
      · rw [map_one,map_one]
        have eq : (1 : HStar F Z) = DirectSum.of _ 0 GradedMonoid.GOne.one := rfl
        rw [eq,samePiece,otherPiece _ (by decide)]
        simp
    | add a b ha hb =>
      rw [map_add,map_add,map_add]
      exact ⟨sumCases ha.1 hb.1,sumCases ha.2 hb.2⟩
    | mul_X q i ih =>
      obtain ⟨a,ha⟩ := he i
      rw [map_mul,ha]
      obtain ⟨h0,h1⟩ := lowProduct μ (e q) a
      refine ⟨.inl h0,?_⟩
      rw [h1]
      split
      · next hi =>
        rcases ih.1 with h|h
        · exact .inl (by rw [h,zero_mul])
        · exact .inr (by rw [h,one_mul,← ha,show i = 0 from Fin.ext hi])
      · exact .inl rfl
  obtain ⟨q,hq⟩ := e.surjective (DirectSum.of _ 1 w)
  have h := (casesP q).2
  rw [hq,samePiece] at h
  exact h.resolve_left fun hz => hw (DirectSum.of_injective (β := H F Z) 1
    (hz.trans (map_zero _).symm))
end JointTopology.Bundles.UniversalRings
end

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs P202.CupProduct
open MvPolynomial
local notation "F" => ZMod 2
variable {Y Z : TopCat.{0}} (μ : NaturalCohomologyRing.{0,0} F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

lemma coverRing [PathConnectedSpace Y] (p : Y ⟶ Z) (lifts : Cover.TwoLifts p) {n : ℕ} :
    letI := (μ.ring Z).gradedRing
    letI := (μ.ring Z).algebra
    letI := (μ.ring Y).gradedRing
    letI := (μ.ring Y).algebra
    ∀ (e : MvPolynomial (Fin (n+1)) F ≃ₐ[F] HStar F Z),
      (∀ i, ∃ a : H F Z (i.val+1), e (X i) = DirectSum.of _ _ a) →
      μ.pullback p (e (X 0)) = 0 ∧
      ∃ g : MvPolynomial (Fin n) F ≃ₐ[F] HStar F Y, ∀ i, g (X i) = μ.pullback p (e (X i.succ)) := by
  letI := (μ.ring Z).gradedRing
  letI := (μ.ring Z).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  intro e he
  obtain ⟨u,hl⟩ := Cover.labelsExist p lifts
  have hs := Cover.splitBij p u lifts hl
  obtain ⟨w,hu,hw⟩ := Cover.nonzero p u lifts hl
  have first := uniqueFirst μ _ hw e he
  have reg (k : ℕ) (b : H F Z k) (hb : (μ.ring Z).product k 1 b (classMap F Z 1 w) = 0) :
      b = 0 := by
    have eq : DirectSum.of (H F Z) k b * e (X 0) = 0 := by
      rw [← first,DirectSum.of_mul_of,(μ.ring Z).product_eq,hb,map_zero]
    obtain ⟨q,hq⟩ := e.surjective (DirectSum.of _ k b)
    rw [← hq,← map_mul] at eq
    have hq0 : q = 0 := (show IsRegular (X 0 : MvPolynomial (Fin (n+1)) F) from isRegular_X).right
      ((e.injective (eq.trans (map_zero e).symm)).trans (zero_mul _).symm)
    apply DirectSum.of_injective (β := H F Z) k
    rw [← hq,hq0,map_zero,map_zero]
  have zero : hPullback F p 1 (classMap F Z 1 w) = 0 := by
    unfold classMap
    rw [hPullback_homologyπ]
    apply (homologyπ_eq_zero_iff_positive F Y 0 _).mpr
    exact ⟨u,hu.trans (cocycleValue_pullback F p 1 w).symm⟩
  apply removeFirst e (μ.pullback p) (pullOnto μ p (Cover.onto p u hs μ w hu reg))
  rw [← first]
  exact pullKernel μ p _ zero (Cover.pullLow p u hs) (Cover.pullPos p u hs μ w hu)

end JointTopology.Bundles.UniversalRings
end

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open TorusLines Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct
open JointTopology.Characteristic Reduction Reductions
open P202Specs.SingularChains P202Specs.AlexanderWhitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

section
variable {X D T : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace T]
  {n : ℕ} (U : PrincipalBundle (isometryGroup ℝ (n+1)) X D)

lemma frameLift [ContractibleSpace T] (num : NumerablePrincipal U) (f : C(T,X)) :
    ∃ a : C(T,D), ∀ t, U.proj (a t) = f t := by
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic T
  obtain ⟨c,_,hc⟩ := U.covers (f x)
  let b := c.section ⟨f x,hc⟩
  have eb : U.proj b = f x := c.section_proj _
  let H := f.comp (h.symm.toContinuousMap.comp ContinuousMap.prodSwap)
  have h0 (t : T) : U.proj (ContinuousMap.const T b t) = H (t,0) := by
    change U.proj b = f (h.symm (0,t))
    exact eb.trans (congrArg f (h.symm.map_zero_left t).symm)
  obtain ⟨g,_,hg,_⟩ := (Covering.principal.{0,0} U num).1.2.1 T H _ h0
  refine ⟨⟨fun t => g (t,1),g.continuous.comp (continuous_id.prodMk continuous_const)⟩,fun t => ?_⟩
  change U.proj (g (t,1)) = _
  rw [hg]
  change f (h.symm (1,t)) = _
  exact congrArg f (h.symm.map_one_left t)

def plusSign : UnitScalars ℝ := ⟨1,by simp⟩
def minusSign : UnitScalars ℝ := ⟨-1,by simp⟩

lemma constSign [PreconnectedSpace T] (f : C(T,UnitScalars ℝ)) :
    (∀ t, f t = plusSign) ∨ ∀ t, f t = minusSign := by
  by_cases h : ∀ t, f t = plusSign
  · exact .inl h
  push Not at h
  obtain ⟨t,ht⟩ := h
  have neg : (f t).val = -1 :=
    ((exteriorChartsTheorem.2.1 _).mp (f t).property).resolve_left fun e => ht (Subtype.ext e)
  right
  intro s
  apply Subtype.ext
  refine ((exteriorChartsTheorem.2.1 _).mp (f s).property).resolve_left fun e => ?_
  obtain ⟨z,hz⟩ := intermediate_value_univ t s (continuous_subtype_val.comp f.continuous)
    (show (0 : ℝ) ∈ Set.Icc (f t).val (f s).val by rw [neg,e]; exact ⟨by norm_num,by norm_num⟩)
  change (f z).val = 0 at hz
  have bad := (f z).property
  rw [hz] at bad
  simp at bad

/-- A frame over a contractible parameter space identifies the two
orientations with the two constant choices of determinant sign. -/
lemma signs [ContractibleSpace T] (num : NumerablePrincipal U) (f : C(T,X)) :
    ∃ a b : C(T,Space U (special ℝ (n+1))),
      (∀ t, Reduction.proj U (special ℝ (n+1)) (a t) = f t) ∧ (∀ t, Reduction.proj U (special ℝ (n+1)) (b t) = f t) ∧
      (∀ t, a t ≠ b t) ∧ ∀ c : C(T,Space U (special ℝ (n+1))),
        (∀ t, Reduction.proj U (special ℝ (n+1)) (c t) = f t) → c = a ∨ c = b := by
  obtain ⟨g,hg⟩ := frameLift U num f
  obtain ⟨e,ef,_⟩ := volumeChartsTheorem (Nat.succ_pos n) U
  have fst (x : D) (z : UnitScalars ℝ) : (e.symm (x,z)).val.1 = x :=
    (ef _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (x,z)))
  let lift (z : UnitScalars ℝ) : C(T,Space U (special ℝ (n+1))) :=
    ⟨fun t => (e.symm (g t,z)).val.2, (e.symm.continuous.comp
      (g.continuous.prodMk continuous_const)).subtype_val.snd⟩
  have hp (z : UnitScalars ℝ) (t : T) : Reduction.proj U (special ℝ (n+1)) (lift z t) = f t :=
    (e.symm (g t,z)).property.symm.trans ((congrArg U.proj (fst _ _)).trans (hg t))
  refine ⟨lift plusSign,lift minusSign,hp _,hp _,?_,?_⟩
  · intro t h
    have eq := e.symm.injective (show e.symm (g t,plusSign) = e.symm (g t,minusSign) from
      Subtype.ext (Prod.ext ((fst _ _).trans (fst _ _).symm) h))
    have bad : (1 : ℝ) = -1 := congrArg (fun a => a.2.val) eq
    norm_num at bad
  · intro c hc
    let s : C(T,UnitScalars ℝ) := ⟨fun t =>
      (e ⟨(g t,c t),(hg t).trans (hc t).symm⟩).2,
      (e.continuous.comp ((g.continuous.prodMk c.continuous).subtype_mk
        (fun t => (hg t).trans (hc t).symm))).snd⟩
    have eq (z : UnitScalars ℝ) (h : ∀ t, s t = z) : c = lift z := by
      ext t
      have ht := e.symm_apply_eq.mpr (show (g t,z) =
          e ⟨(g t,c t),(hg t).trans (hc t).symm⟩ from Prod.ext (ef ⟨(g t,c t),(hg t).trans (hc t).symm⟩).symm (h t).symm)
      exact congrArg (fun a => a.val.2) ht.symm
    exact (constSign s).imp (eq _) (eq _)

end
end JointTopology.Bundles.UniversalRings
end

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open TorusLines Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct
open JointTopology.Characteristic Reduction Reductions
open P202Specs.SingularChains P202Specs.AlexanderWhitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

lemma quotientLifts {n : ℕ}
    (U : PrincipalBundle (isometryGroup ℝ (n+1)) (B ℝ (n+1)) (E ℝ (n+1)))
    (num : NumerablePrincipal U) :
    ∃ p : C(Space U (special ℝ (n+1)), B ℝ (n+1)),
      ⇑p = Reduction.proj U (special ℝ (n+1)) ∧ Cover.TwoLifts (TopCat.ofHom p) := by
  let J := special ℝ (n+1)
  let p : C(Space U J,B ℝ (n+1)) :=
    ⟨Reduction.proj U J, (openOrbit U J).continuous_comp_iff.mp U.continuous_proj⟩
  refine ⟨p,rfl,?_⟩
  intro k s
  let T := Convexity.StdSimplex ℝ (Fin (k+1))
  letI : ContractibleSpace T :=
    @Homeomorph.contractibleSpace T (P202.CupProduct.DiagonalModels.model.{0} k) _ _
      (P202.CupProduct.DiagonalModels.model_contractible k) Homeomorph.ulift.symm
  let A := TopCat.of (Space U J)
  let D := TopCat.of (B ℝ (n+1))
  obtain ⟨a,b,ha,hb,hd,he⟩ := signs U num (simplexEquiv D k s)
  have post (x : Simplex A k) :
      postSimplex (TopCat.ofHom p) k x = s ↔
        ∀ t, p (simplexEquiv A k x t) = simplexEquiv D k s t := by
    rw [← (simplexEquiv D k).injective.eq_iff]
    unfold postSimplex
    rw [P202.SingularChains.simplexEquiv_postcomp]
    exact ContinuousMap.ext_iff
  refine ⟨(simplexEquiv A k).symm a,(simplexEquiv A k).symm b,(post _).mpr ?_,
    (post _).mpr ?_,?_,?_⟩
  · rw [Equiv.apply_symm_apply]
    exact ha
  · rw [Equiv.apply_symm_apply]
    exact hb
  · rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hd
  · intro c hc
    exact (he _ ((post c).mp hc)).imp ((simplexEquiv A k).eq_symm_apply.mpr)
      ((simplexEquiv A k).eq_symm_apply.mpr)

theorem oriented_conditional (realRings : UniversalRings.realType) : orientedType := by
  intro μ
  refine ⟨⟨(realRings μ 0).choose⟩,?_⟩
  intro n
  obtain ⟨e,he⟩ := realRings μ (n+1)
  obtain ⟨U,V,m,st,link,hx⟩ := he (Nat.succ_pos n)
  obtain ⟨p,hp,lifts⟩ := quotientLifts U st.2.2.1
  refine ⟨U,V,m,p,st,link,hp,?_⟩
  letI : PathConnectedSpace (E ℝ (n+1)) := (Grass.weakStiefel ℝ (n+1)).1
  letI : PathConnectedSpace (TopCat.of (Space U (special ℝ (n+1)))) :=
    inferInstanceAs (PathConnectedSpace (Quotient (orbits U (special ℝ (n+1)))))
  have degrees (i : Fin (n+1)) : ∃ a : H (ZMod 2) (TopCat.of (B ℝ (n+1))) (i.val+1),
      e (MvPolynomial.X i) = DirectSum.of _ _ a := by
    rw [hx]
    have move (k : ℕ) (hk : k = i.val+1) (b : H (ZMod 2) (TopCat.of (B ℝ (n+1))) k) :
        ∃ a : H (ZMod 2) (TopCat.of (B ℝ (n+1))) (i.val+1), DirectSum.of _ k b = DirectSum.of _ _ a := by
      subst k
      exact ⟨b,rfl⟩
    exact move _ (Nat.one_mul _) _
  obtain ⟨hz,g,hg⟩ := coverRing μ (TopCat.ofHom p) lifts e degrees
  refine ⟨?_,g,fun i => ?_⟩
  · rw [hx] at hz
    exact hz
  · rw [hg,hx]
    rfl

end JointTopology.Bundles.UniversalRings
end

theorem _root_.«JointTopology».«Bundles».«UniversalRings».«oriented» : _root_.«JointTopology».«Bundles».«UniversalRings».«orientedType» :=
  @_root_.«JointTopology».«Bundles».«UniversalRings».«oriented_conditional» (@_root_.«JointTopology».«Bundles».«UniversalRings».«real»)
