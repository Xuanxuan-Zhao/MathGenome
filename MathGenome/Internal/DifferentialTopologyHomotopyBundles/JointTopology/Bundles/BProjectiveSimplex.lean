import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DLinearSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSimplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
open CategoryTheory P202Specs
open scoped TensorProduct
namespace JointTopology.ProjectiveSimplex
open ProjectiveRingSpec DiskProduct DLinearSign
open private represents_unique interpolate interpolate_nonzero valueAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open ComplexProjectiveRing RelativeSingularChains LocalOrientation
open P202.ComplexProjectiveRing LinearSignSpec DiskSpec

def orderedChart (n : ℕ) : DiskSpec.punctured (2*n) ⟶
    localPair (P202.ComplexProjective.Space n) (projectiveOrigin n) :=
  induced (OrientationSpec.frame (2*n)) ≫ (orderedRealComplexLocalPairIso n).hom ≫
    openEmbeddingLocalMap (P202.ComplexProjective.affineChart n n le_rfl)
      (P202.ComplexProjective.affineChart_top_openEmbedding n) 0

def euclideanSimplex (k : ℕ) : SpheresDisks.simplexPair k ⟶ DiskSpec.punctured k :=
  positiveRealLocalSimplex k ≫ induced (OrientationSpec.frame k).symm

lemma simplex_chart (n : ℕ) (F : ComplexFundamentalData n) :
    euclideanSimplex (2*n) ≫ orderedChart n = F.localSimplex := by
  apply PairMap.ext
  ext x
  exact (F.localSimplex_formula x).symm

def simplexValue (k : ℕ) :=
  (relativeHomologyFunctor ℤ ℤ (k : ℤ)).map (euclideanSimplex k)
    (SpheresDisks.classOf ℤ _ (k : ℤ)
      (SpheresDisks.relativeAffineChain ℤ ℤ k 1) (positiveSimplex_cycle k))

lemma orientation_of_simplex (hs : ∀ n, Oriented ℤ
    (ContinuousLinearEquiv.refl ℝ (E (2*n))) 1 (simplexValue (2*n))) : positiveType := by
  intro n F
  refine ⟨orderedChart n, fun _ => rfl, simplexValue (2*n), hs n, ?_⟩
  rw [← F.orientation_positive, ← simplex_chart n F, Functor.map_comp]
  rfl

open SingularChains SpheresDisks ShuffleModel PrismHomotopy
open P202.TransverseThomProduct
open AlexanderWhitney

/-- The first step is horizontal. The remaining q+1 vertices all project
to the second endpoint, so that endpoint gets weight q+1. -/
def hw (q : ℕ) (i : Fin 2) : ℝ := if i = 0 then 1 else (q : ℝ)+1
/-- Both endpoints of the horizontal step project to the initial vertical vertex. -/
def vw (q : ℕ) (i : Fin (q+1)) : ℝ := if i = 0 then 2 else 1
lemma hp (q : ℕ) (i : Fin 2) : 0 < hw q i := by unfold hw; split <;> positivity
lemma vp (q : ℕ) (i : Fin (q+1)) : 0 < vw q i := by unfold vw; split <;> positivity

def weighted (n : ℕ) (w : Fin (n+1) → ℝ) (h : ∀ i, 0 < w i) :
    simplexPair n ⟶ punctured n :=
  weightedPositiveRealLocalSimplex n w h ≫ induced (OrientationSpec.frame n).symm

/-- Interpolate from the positive coordinates to the weighted shuffle.
The first coordinate ends at the mean of all the input coordinates. -/
def mix (q : ℕ) (t : ℝ) (y : Fin (1+q) → ℝ) :=
  Fin.append (fun _ : Fin 1 => (1-t)*y (Fin.castAdd q 0) +
    t*((∑ i, y i)/((q : ℝ)+1)))
    (fun j : Fin q => y (Fin.natAdd 1 j) - t*y (Fin.castAdd q 0)/2)

lemma mix_zero (q : ℕ) (y : Fin (1+q) → ℝ) : mix q 0 y = y := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i; fin_cases i; simp [mix]
  · intro j; simp [mix]

/-- In the kernel each tail entry is t/2 times the head. The first equation
then forces the head to vanish, even at the ends of the homotopy. -/
lemma mix_inj (q : ℕ) (t : unitInterval) (y : Fin (1+q) → ℝ)
    (h : mix q t y = 0) : y = 0 := by
  have ha := congrFun h (Fin.castAdd q 0)
  simp only [mix, Fin.append_left, Pi.zero_apply] at ha
  have hb (j : Fin q) : y (Fin.natAdd 1 j) = t.val*y (Fin.castAdd q 0)/2 := by
    have e := congrFun h (Fin.natAdd 1 j)
    simp only [mix, Fin.append_right, Pi.zero_apply] at e
    exact sub_eq_zero.mp e
  have hs : (∑ i, y i) = (1 + q*t.val/2)*y (Fin.castAdd q 0) := by
    rw [Fin.sum_univ_add]
    simp [hb]
    ring
  rw [hs] at ha
  have ht := t.property.1
  have hc : 0 < (1-t.val) + t.val*((1+q*t.val/2)/((q : ℝ)+1)) := by
    rcases t.property.2.eq_or_lt with e|e
    · rw [e]; simp; positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (by positivity)
  have hz : y (Fin.castAdd q 0) = 0 := by
    apply (mul_eq_zero.mp (_ : ((1-t.val) + t.val*((1+q*t.val/2)/((q : ℝ)+1))) *
      y (Fin.castAdd q 0) = 0)).resolve_left hc.ne'
    convert ha using 1
    ring
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i; fin_cases i; exact hz
  · intro j; simp [hb,hz]

lemma mix_cont (q : ℕ) :
    Continuous (fun z : ℝ × (Fin (1+q) → ℝ) => mix q z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [mix, Fin.append_left, Fin.append_right] <;> fun_prop

def reference (q : ℕ) : simplexPair (1+q) ⟶ localPair (Fin (1+q) → ℝ) 0 where
  map := TopCat.ofHom ⟨fun x => mix q 1 (positiveSimplexCoordinates (1+q) x),
    (mix_cont q).comp (continuous_const.prodMk (positiveSimplexCoordinates_continuous _))⟩
  mapsTo := fun x hx e => positiveSimplexCoordinates_ne_zero_on_boundary _ x hx
    (mix_inj q 1 _ e)

def deformation (q : ℕ) : PairHomotopy (positiveRealLocalSimplex (1+q)) (reference q) where
  homotopy := {
    toFun := fun tx => mix q tx.1.val (positiveSimplexCoordinates (1+q) tx.2)
    continuous_toFun := (mix_cont q).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((positiveSimplexCoordinates_continuous (1+q)).comp continuous_snd))
    map_zero_left := fun _ => mix_zero q _
    map_one_left := fun _ => rfl }
  preserves := fun t x e => positiveSimplexCoordinates_ne_zero_on_boundary _ x.val x.property
    (mix_inj q t _ e)

lemma first_weight (q : ℕ) (x : StdSimplex (1+q)) :
    (parametrization (horizontalThenVertical 1 q) x).1.weights 0 = x.weights 0 := by
  change weights (x.map (horizontalThenVertical 1 q).horizontal) 0 = _
  rw [← P202.ShuffleModel.ambientMap_weights]
  unfold ambientMap
  have hh (k : Fin (1+q+1)) : (horizontalThenVertical 1 q).horizontal k = 0 ↔ k = 0 := by
    change (⟨min k.val 1, _⟩ : Fin 2) = 0 ↔ k = 0
    simp only [Fin.ext_iff, Fin.val_zero]
    omega
  simp_rw [hh]
  rw [Finset.sum_filter]
  simp [weights]

lemma tail_weight (q : ℕ) (x : StdSimplex (1+q)) (j : Fin q) :
    (parametrization (horizontalThenVertical 1 q) x).2.weights j.succ =
      x.weights (Fin.natAdd 1 j).succ := by
  change weights (x.map (horizontalThenVertical 1 q).vertical) j.succ = _
  rw [← P202.ShuffleModel.ambientMap_weights]
  unfold ambientMap
  have hh (k : Fin (1+q+1)) : (horizontalThenVertical 1 q).vertical k = j.succ ↔
      k = (Fin.natAdd 1 j).succ := by
    change (⟨k.val-1, _⟩ : Fin (q+1)) = j.succ ↔ _
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_natAdd]
    omega
  simp_rw [hh]
  rw [Finset.sum_filter]
  simp [weights]

lemma mix_formula (q : ℕ) (x : StdSimplex (1+q)) :
    Fin.append
      (weightedSimplexCoordinates 1 (hw q) (parametrization (horizontalThenVertical 1 q) x).1)
      (weightedSimplexCoordinates q (vw q) (parametrization (horizontalThenVertical 1 q) x).2) =
    mix q 1 (positiveSimplexCoordinates (1+q) x) := by
  let z := parametrization (horizontalThenVertical 1 q) x
  have hh : z.1.weights 0 + z.1.weights 1 = 1 := by
    have h := z.1.total_of_fintype
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    exact h
  have h0 : z.1.weights 0 = x.weights 0 := first_weight q x
  have ht := x.total_of_fintype
  rw [Fin.sum_univ_succ] at ht
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i
    fin_cases i
    change Fin.append (weightedSimplexCoordinates 1 (hw q) z.1)
      (weightedSimplexCoordinates q (vw q) z.2) (Fin.castAdd q 0) = _
    simp [mix, weightedSimplexCoordinates, hw, positiveSimplexCoordinates, Finset.sum_sub_distrib]
    rw [h0] at hh ⊢
    field_simp
    linarith
  · intro j
    have hv := z.2.total_of_fintype
    rw [Fin.sum_univ_succ] at hv
    simp only [z,tail_weight] at hv
    rw [Fin.sum_univ_add] at ht
    simp only [Fin.sum_univ_one] at ht
    simp [mix, weightedSimplexCoordinates, vw, positiveSimplexCoordinates, tail_weight]
    linarith

def cell {n : ℕ} {P : Pair.{0}} (f : simplexPair n ⟶ P) :=
  postSimplex f.map n (affineSimplex n)

lemma single_push {n : ℕ} {P : Pair.{0}} (f : simplexPair n ⟶ P) :
    push ℤ f (affineChain ℤ n 1) = Finsupp.single (cell f) 1 :=
  P202.SingularChains.chainMap_single ℤ ℤ f.map n (affineSimplex n) 1

lemma injective_cell (n : ℕ) (w : Fin (n+1) → ℝ) (h : ∀ i, 0 < w i) :
    Function.Injective (simplexEquiv (punctured n).space n (cell (weighted n w h))) := by
  intro x y e
  apply weightedSimplexCoordinates_injective n w h
  unfold cell at e
  rw [mappedAffineSimplex_formula, mappedAffineSimplex_formula] at e
  exact congrArg (fun u : E n => ⇑u) e

def refE (q : ℕ) := reference q ≫ induced (OrientationSpec.frame (1+q)).symm

/-- Only the horizontal-first shuffle meets the origin. Its sign is +1. -/
lemma localize (q : ℕ) :
    rel ℤ (punctured (1+q)) (push ℤ (joinLocal 1 q)
      (cross ℤ (push ℤ (weighted 1 (hw q) (hp q)) (affineChain ℤ 1 1))
        (push ℤ (weighted q (vw q) (vp q)) (affineChain ℤ q 1)))) =
    rel ℤ (punctured (1+q)) (push ℤ (refE q) (affineChain ℤ (1+q) 1)) := by
  let F := weighted 1 (hw q) (hp q)
  let G := weighted q (vw q) (vp q)
  let s := horizontalThenVertical 1 q
  let P := prodPair (punctured 1) (punctured q)
  have center :
      (simplexEquiv (punctured 1).space 1 (cell F)
        (parametrization s Convexity.StdSimplex.barycenter).1,
       simplexEquiv (punctured q).space q (cell G)
        (parametrization s Convexity.StdSimplex.barycenter).2) =
      ((0 : E 1), (0 : E q)) := by
    simp only [cell, mappedAffineSimplex_formula]
    have e := mix_formula q Convexity.StdSimplex.barycenter
    rw [positiveSimplexCoordinates_barycenter] at e
    apply Prod.ext
    · apply PiLp.ext
      intro i
      have a := congrFun e (Fin.castAdd q i)
      simp only [Fin.append_left, mix, Pi.zero_apply, Finset.sum_const_zero,
        zero_div, mul_zero, add_zero] at a
      exact a
    · apply PiLp.ext
      intro i
      have a := congrFun e (Fin.natAdd 1 i)
      simp only [Fin.append_right, mix, Pi.zero_apply, zero_div, mul_zero, sub_zero] at a
      exact a
  have loc : rel ℤ P (shuffleGenerator ℤ (cell F) (cell G)) =
      rel ℤ P (Finsupp.single (shuffleSimplex s (cell F) (cell G)) 1) :=
    relativeChainProjection_shuffle_productFaces ℤ _ _ s
      (horizontalThenVertical_sign 1 q) (injective_cell _ _ _) (injective_cell _ _ _) _ _ center
  have eq : postSimplex (joinLocal 1 q).map (1+q) (shuffleSimplex s (cell F) (cell G)) =
      cell (refE q) := by
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro x
    unfold cell
    rw [mappedAffineSimplex_formula]
    unfold postSimplex
    erw [P202.SingularChains.simplexEquiv_postcomp, ContinuousMap.comp_apply,
      P202.ShuffleModel.simplex_formula]
    erw [mappedAffineSimplex_formula, mappedAffineSimplex_formula]
    exact congrArg (WithLp.toLp 2) (mix_formula q x)
  rw [single_push, single_push, single_push, ← rel_push]
  unfold cross
  erw [P202.ShuffleModel.component_basis]
  rw [loc, rel_push]
  have e : push ℤ (joinLocal 1 q) (Finsupp.single (shuffleSimplex s (cell F) (cell G)) 1) =
      Finsupp.single (cell (refE q)) 1 :=
    (P202.SingularChains.chainMap_single ℤ ℤ (joinLocal 1 q).map _ _ _).trans
      (congrArg (fun a => Finsupp.single a (1 : ℤ)) eq)
  rw [e]

lemma affine_rep (n : ℕ) : Represents ℤ (simplexPair n) (affineChain ℤ n 1)
    (SpheresDisks.classOf ℤ _ (n : ℤ) (relativeAffineChain ℤ ℤ n 1) (positiveSimplex_cycle n)) :=
  ⟨positiveSimplex_cycle n, rfl⟩

lemma weighted_rep (n : ℕ) (w : Fin (n+1) → ℝ) (h : ∀ i, 0 < w i) :
    Represents ℤ (punctured n) (push ℤ (weighted n w h) (affineChain ℤ n 1))
      (simplexValue n) := by
  have a := represents_push ℤ (weighted n w h) (affine_rep n)
  unfold weighted at a
  rw [Functor.map_comp, weightedPositiveRealLocalSimplex_homology_eq, ← Functor.map_comp] at a
  exact a

lemma reference_rep (q : ℕ) :
    Represents ℤ (punctured (1+q)) (push ℤ (refE q) (affineChain ℤ (1+q) 1))
      (simplexValue (1+q)) := by
  have a := represents_push ℤ (refE q) (affine_rep (1+q))
  unfold refE at a
  rw [Functor.map_comp, ← (P202.PrismHomotopy.relativeHomology ℤ ℤ (deformation q) _).1,
    ← Functor.map_comp] at a
  exact a

/-- Replace the two weighted factors by radial box representatives, using
the ordered product theorem before concatenating their coordinate blocks. -/
lemma step (q : ℕ) (h₁ : simplexValue 1 = model ℤ 1)
    (hq : simplexValue q = model ℤ q) : simplexValue (1+q) = model ℤ (1+q) := by
  obtain ⟨f,hf⟩ := radial 1
  obtain ⟨g,hg⟩ := radial q
  obtain ⟨k,hk⟩ := radial (1+q)
  obtain ⟨_,ord,⟨y,hy,hy'⟩⟩ := (DiskProduct.ordered ℤ 1 q).2.2 f g k hf hg hk
  have a := weighted_rep 1 (hw q) (hp q)
  have b := weighted_rep q (vw q) (vp q)
  rw [h₁] at a
  rw [hq] at b
  obtain ⟨z,hz,hz'⟩ := ord.2 1 1 _ _
    ⟨_,a,by rw [one_smul]; exact modelRep ℤ hf⟩
    ⟨_,b,by rw [one_smul]; exact modelRep ℤ hg⟩
  rw [one_mul,one_smul] at hz'
  rw [push_comp, push_cross, ← push_comp, ← push_comp] at hy
  have c := represents_push ℤ (joinLocal 1 q) hz
  have d := represents_push ℤ (joinLocal 1 q) hz'
  exact (represents_unique ℤ c (reference_rep q) (localize q)).symm.trans
    ((represents_unique ℤ d hy rfl).trans (represents_unique ℤ hy' (modelRep ℤ hk) rfl))

lemma zero_eq : simplexValue 0 = model ℤ 0 := by
  obtain ⟨f,hf⟩ := radial 0
  apply represents_unique ℤ (represents_push ℤ (euclideanSimplex 0) (affine_rep 0))
    (modelRep ℤ hf)
  rw [single_push]
  have eq : push ℤ (localCube f) (boxChain ℤ 0) =
      Finsupp.single (postSimplex (localCube f).map 0
        (DiskSpec.vertex (X := (cube 0).space) (fun _ => 0))) 1 :=
    P202.SingularChains.chainMap_single ℤ ℤ (localCube f).map _ _ _
  rw [eq]
  congr 2
  apply (simplexEquiv _ _).injective
  apply ContinuousMap.ext
  intro x
  exact Subsingleton.elim (α := E 0) _ _

lemma edge_eq : boxChain ℤ 1 = Finsupp.single edge 1 := by
  let v := DiskSpec.vertex (X := (cube 0).space) (fun _ => 0)
  change push ℤ (joinCube 0 1) (shuffleComponent ℤ (cube 0).space (cube 1).space 0 1
    (Finsupp.single v 1 ⊗ₜ[ℤ] Finsupp.single edge 1)) = _
  erw [P202.ShuffleModel.component_zero_left]
  refine (P202.SingularChains.chainMap_single ℤ ℤ (joinCube 0 1).map _ _ _).trans ?_
  congr 1
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  apply ContinuousMap.ext
  intro x
  funext i
  erw [ContinuousMap.comp_apply, P202.ShuffleModel.simplex_formula]
  fin_cases i
  change Fin.append (simplexEquiv (cube 0).space 0 v (x.map (zeroLeft 1).horizontal))
    (simplexEquiv (cube 1).space 1 edge (x.map id)) (Fin.natAdd 0 (0 : Fin 1)) = _
  rw [Fin.append_right, Convexity.StdSimplex.map_id]
  rfl

lemma coord_one (x : StdSimplex 1) :
    positiveSimplexCoordinates 1 x 0 = 2 * (Convexity.StdSimplex.homeomorphI x : ℝ) - 1 := by
  have h := x.total_of_fintype
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change x.weights 0 + x.weights 1 = 1 at h
  change x.weights 1 - x.weights 0 = 2 * x.weights 1 - 1
  linarith

def intervalMap : simplexPair 1 ⟶ cube 1 where
  map := TopCat.ofHom ⟨fun x _ => Convexity.StdSimplex.homeomorphI x,
    continuous_pi fun _ => Convexity.StdSimplex.homeomorphI.continuous⟩
  mapsTo := by
    intro x hx
    have h := x.total_of_fintype
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change x.weights 0 + x.weights 1 = 1 at h
    obtain ⟨i,hi⟩ := hx
    refine ⟨0,?_⟩
    fin_cases i
    · right
      apply Subtype.ext
      change x.weights 1 = 1
      change x.weights 0 = 0 at hi
      linarith
    · left
      exact Subtype.ext hi

lemma interval_push : push ℤ intervalMap (affineChain ℤ 1 1) = boxChain ℤ 1 := by
  rw [single_push, edge_eq]
  congr 1

lemma one_eq : simplexValue 1 = model ℤ 1 := by
  obtain ⟨f,hf⟩ := radial 1
  have H : PairHomotopy (euclideanSimplex 1) (intervalMap ≫ localCube f) := by
    refine ⟨interpolate _ _,?_⟩
    intro t x
    obtain ⟨a,ha,h⟩ := hf.2 (intervalMap.map x.val)
    have hn : positiveSimplexCoordinates 1 x.val 0 ≠ 0 := by
      intro e
      apply positiveSimplexCoordinates_ne_zero_on_boundary 1 x.val x.property
      funext i
      fin_cases i
      exact e
    apply interpolate_nonzero _ _ _ _ 0 1 a (positiveSimplexCoordinates 1 x.val 0)
      one_pos ha hn
    · rw [one_mul]; rfl
    · rw [coord_one]; exact h 0
  unfold simplexValue
  rw [(P202.PrismHomotopy.relativeHomology ℤ ℤ H _).1]
  apply represents_unique ℤ (represents_push ℤ _ (affine_rep 1)) (modelRep ℤ hf)
  rw [push_comp,interval_push]

lemma comparison_eq (n : ℕ) : simplexValue n = model ℤ n := by
  induction n with
  | zero => exact zero_eq
  | succ n ih =>
    rw [Nat.add_comm n 1]
    exact step n one_eq ih

theorem positive : ProjectiveSimplexSpec.positiveType := by
  apply orientation_of_simplex
  intro n
  rw [comparison_eq]
  have e : induced (ContinuousLinearEquiv.refl ℝ (E (2*n))) = 𝟙 (punctured (2*n)) := by
    apply PairMap.ext
    rfl
  have h := oriented ℤ (ContinuousLinearEquiv.refl ℝ (E (2*n))) 1
  unfold framed at h
  rw [e] at h
  erw [CategoryTheory.Functor.map_id, ModuleCat.id_apply, Units.val_one, one_smul] at h
  exact h

end JointTopology.ProjectiveSimplex
