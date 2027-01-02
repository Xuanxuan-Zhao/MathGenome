import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsRelativeLaws

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {p n i j : ℕ} {X Y : BasedSpace.{0}}

private lemma val_injective (X : BasedSpace.{0}) (p j : ℕ) :
    Function.Injective (rVal (pt X) (ZMod p) j) := by
  intro a b h
  apply (ModuleCat.mono_iff_injective ((RC (pt X) (ZMod p)).iCycles (j : ℤ))).mp inferInstance
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (RelativeLaws.coordinates (pt X) j).1 x
  exact DFunLike.congr_fun h w

theorem annihilate (y : H X (ZMod p) j) : p • y = 0 := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) j y
  have h : p • a = 0 := by
    apply val_injective X p j
    rw [map_nsmul, map_zero]
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  rw [← map_nsmul, h, map_zero]

private lemma coefficient_add (hp : Nat.Prime p) (y : H X (ZMod p) j) (a b : ZMod p) :
    (a+b).val • y = a.val • y + b.val • y := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_add, ← add_nsmul]
  have e := congrArg (fun k : ℕ => k • y) (Nat.mod_add_div (a.val+b.val) p)
  rwa [add_nsmul, Nat.mul_comm p, mul_smul, annihilate, smul_zero, add_zero] at e

variable (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
  (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n))

theorem eval_zero : eval c A x b π (0 : V p n i j) = 0 := by
  simp [eval]

theorem eval_add (hp : Nat.Prime p) (v w : V p n i j) :
    eval c A x b π (v+w) = eval c A x b π v + eval c A x b π w := by
  unfold eval
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ => coefficient_add hp _)

theorem eval_single (hp : Nat.Prime p) (u : Basis p n i j) :
    eval c A x b π (Finsupp.single u 1) = value c A x b π u := by
  unfold eval
  rw [Finsupp.sum_single_index (by simp), ZMod.val_one'' hp.ne_one, one_smul]

def evalHom (hp : Nat.Prime p) : V p n i j →+ H X (ZMod p) j where
  toFun := eval c A x b π
  map_zero' := eval_zero c A x b π
  map_add' := eval_add c A x b π hp

variable (b' : Cups p (pt Y))

private lemma cup_pull (hb : IsCup b) (hb' : IsCup b') (f : BasedMap Y X)
    (r s : ℕ) (y : H X (ZMod p) r) (z : H X (ZMod p) s) :
    pullH f (ZMod p) (r+s) (b r s y z) =
      b' r s (pullH f (ZMod p) r y) (pullH f (ZMod p) s z) := by
  obtain ⟨u,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) r y
  obtain ⟨v,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) s z
  obtain ⟨t,ht,et⟩ := hb r s u v
  obtain ⟨a,ha,ea⟩ := hb' r s
    (HomologicalComplex.cyclesMap (relPull (pointed f) (ZMod p)) (r : ℤ) u)
    (HomologicalComplex.cyclesMap (relPull (pointed f) (ZMod p)) (s : ℤ) v)
  unfold pullH
  rw [← et, RelativeLaws.rClass_pull, RelativeLaws.rClass_pull, RelativeLaws.rClass_pull, ← ea]
  apply congrArg (rClass (pt Y) (ZMod p) (r+s))
  apply val_injective
  rw [RelativeLaws.rVal_pull, ht, RelativeLaws.cup_pull, ha,
    RelativeLaws.rVal_pull, RelativeLaws.rVal_pull]

private lemma pull_grade {d : ℕ} (e : d = j) (f : BasedMap Y X) (y : H X (ZMod p) d) :
    pullH f (ZMod p) j (regrade e y) = regrade e (pullH f (ZMod p) d y) := by
  subst j
  rfl

lemma slots_natural (hb : IsCup b) (hb' : IsCup b') (f : BasedMap Y X)
    (l : List (Slot p n)) (q : Fin l.length → BasedMap X (K (ZMod p) n)) :
    pullH f (ZMod p) (l.map Sigma.fst).sum (slots c A x b l q) =
      slots c A x b' l (fun r => (q r).comp f) := by
  induction l with
  | nil => exact map_zero _
  | cons s l ih =>
    cases l with
    | nil => rw [slots, slots, pull_grade, EMNormalization.pull_comp]
    | cons t l =>
      rw [slots, slots]
      refine (cup_pull b b' hb hb' f s.1 ((t::l).map Sigma.fst).sum
        (pullH (q 0) (ZMod p) s.1 (monomialValue c A x s.2))
        (slots c A x b (t::l) (fun r => q r.succ))).trans ?_
      rw [ih, EMNormalization.pull_comp]
      rfl

lemma value_natural (hb : IsCup b) (hb' : IsCup b') (f : BasedMap Y X)
    (u : Basis p n i j) :
    pullH f (ZMod p) j (value c A x b π u) =
      value c A x b' (fun r => (π r).comp f) u := by
  unfold value
  rw [pull_grade, slots_natural c A x b b' hb hb']

theorem eval_natural (hb : IsCup b) (hb' : IsCup b') (f : BasedMap Y X)
    (v : V p n i j) :
    pullH f (ZMod p) j (eval c A x b π v) =
      eval c A x b' (fun r => (π r).comp f) v := by
  simp only [eval, Finsupp.sum, map_sum, map_nsmul, value_natural c A x b π b' hb hb']

end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
