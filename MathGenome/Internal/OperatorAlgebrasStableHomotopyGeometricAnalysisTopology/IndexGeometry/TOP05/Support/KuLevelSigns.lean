import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuLevelSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuCubeSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalMap

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.KuLevelSigns
open BottDiagonalMapSpec BottDiagonalProductSpec ConnectiveSpec ConfigurationSpec PermutationSpec
open OrthogonalSpec IndexGeometry.TOP05.Convolution
open KuStableProduct (up up_apply stepEquiv)
open private sp move from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DiagonalRing
set_option maxHeartbeats 800000

def C := KuLevelSignsSpec.C

theorem domain : KuLevelSignsSpec.domain := by
  intro M l n h s x y e
  exact (KuCubeSigns.stable M (n+2-l) l n (by omega) s x y e).2

private lemma at_tail (X : Seq.{0}) (d : ℤ) (i : ℕ)
    (x : CubeAt X (tailStart d+i) (excessDegree d+i)) :
    cls X d (by have := tail_degree d i; omega) x =
      colimit.ι (stablePiDiagram X.obj d) i (Additive.ofMul (Quotient.mk' x)) := by
  have aux (j : ℕ) (hj : j = i) (hk : tailStart d+i = tailStart d+j)
      (hn : excessDegree d+i = excessDegree d+j) :
      colimit.ι (stablePiDiagram X.obj d) j (Additive.ofMul (Quotient.mk'
        (cast (congrArg₂ (fun a b => ↥(CubeAt X a b)) hk hn) x))) =
        colimit.ι (stablePiDiagram X.obj d) i (Additive.ofMul (Quotient.mk' x)) := by
    subst j
    rfl
  exact aux (tailStart d+i-tailStart d) (by omega) (by omega) (by omega)

private lemma step (X : Seq.{0}) (d : ℤ) {l n : ℕ} (h : d + l = n + (2 : ℤ))
    (x : CubeAt X l n) :
    cls X d (k := l+1) (n := n+1) (by omega)
      (mapLoop (X.obj.structureMap l) (suspendLoop x)) = cls X d h x := by
  obtain ⟨i,rfl,rfl⟩ : ∃ i, l = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨l-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  rw [at_tail X d (i+1),at_tail X d i]
  have H := ConcreteCategory.congr_hom (colimit.w (stablePiDiagram X.obj d)
    (homOfLE (Nat.le_succ i))) (Additive.ofMul (Quotient.mk' x))
  simp only [stablePiDiagram,Functor.ofSequence_map_homOfLE_succ] at H
  exact H

lemma coefficient (M : Model) {l n d : ℕ} (h : l ≤ n+2)
    (hd : d+l = n+2) (x : CubicalLoop (n+2) (level l)) :
    KuLevelSignsSpec.C M l n x h =
    M.c d (cls (spectrum M.a M.v) d (k := l) (n := n) (by omega) x) := by
  obtain rfl : d = n+2-l := by omega
  rfl

theorem suspension : KuLevelSignsSpec.suspension := by
  intro M l n h x
  refine (coefficient M (l := l+1) (n := n+1) (d := n+2-l) _ (by omega) _).trans ?_
  exact congrArg (M.c _) (step (spectrum M.a M.v) (n+2-l : ℕ) (l := l) (n := n) (by omega) x)

variable {l n : ℕ}

private def ins (x : OrthogonalSpec.V l) (r : ℝ) : OrthogonalSpec.V (l+1) :=
  (standard l r).vec + (standard l r).emb x

@[simp] private lemma ins_zero (x : OrthogonalSpec.V l) (r : ℝ) : ins x r 0 = r := by
  simp [ins,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner]

@[simp] private lemma ins_succ (x : OrthogonalSpec.V l) (r : ℝ) (i : Fin l) :
    ins x r i.succ = x i := by
  simp [ins,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

private abbrev front (l : ℕ) := Equiv.swap (0 : Fin (l+2)) (0 : Fin (l+1)).succ

private lemma interchange (l : ℕ) (s t : I) :
    compose (permutation (front l)) (compose (circle (l+1) t) (circle l s)) =
    compose (circle (l+1) s) (circle l t) := by
  unfold circle
  split_ifs
  · apply jext
    intro x
    refine ⟨_,?_,(sSome (standard l _) x).comp (sSome (standard (l+1) _) _)⟩
    apply sends.comp ((sSome (standard l _) x).comp (sSome (standard (l+1) _) _))
    apply sp
    change ∀ i, ins (ins x _) _ i = ins (ins x _) _ (front l i)
    intro i
    cases i using Fin.cases with
    | zero => simp only [front,Equiv.swap_apply_left,ins_zero,ins_succ]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [front,Equiv.swap_apply_right,ins_zero,ins_succ]
      | succ i =>
        rw [front,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.succ)
          ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))]
        simp
  all_goals rfl

private lemma lift_swap (i j : Fin l) (t : I) :
    compose (permutation (Equiv.swap i.succ j.succ)) (circle l t) =
      compose (circle l t) (permutation (Equiv.swap i j)) := by
  unfold circle
  split
  · apply jext
    intro x
    obtain ⟨y,hy,e⟩ := move (Equiv.swap i j) x
    refine ⟨_,?_,hy.comp (sSome (standard l _) y)⟩
    apply sends.comp (sSome (standard l _) x)
    apply sp
    change ∀ k, ins x _ k = ins y _ (Equiv.swap i.succ j.succ k)
    intro k
    cases k using Fin.cases with
    | zero => rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]; simp
    | succ k =>
      have h : Equiv.swap i.succ j.succ k.succ = (Equiv.swap i j k).succ := by
        simp [Equiv.swap_apply_def, apply_ite Fin.succ]
      rw [h,ins_succ,ins_succ,e]
  · rfl

private abbrev lastSwap (p : ℕ) :=
  Equiv.swap (Fin.last p).castSucc (Fin.last (p+1))

private lemma times {p : ℕ} (w : Fin p → I) (s t : I) :
    (Fin.snoc (Fin.snoc w s) t : Fin (p+2) → I) ∘ lastSwap p =
      Fin.snoc (Fin.snoc w t) s := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [lastSwap]
  | cast i =>
    cases i using Fin.lastCases with
    | last => simp [lastSwap]
    | cast i =>
      simp only [Function.comp_apply,lastSwap,Equiv.swap_apply_of_ne_of_ne
        (show i.castSucc.castSucc ≠ (Fin.last p).castSucc by simp) (show i.castSucc.castSucc ≠ Fin.last (p+1) by simp),
        Fin.snoc_castSucc]

private abbrev B (l n : ℕ) := CubicalLoop (n+2) (level l)
private abbrev H (l n : ℕ) := HomotopyGroup.Pi (n+2) (level l) (level l).point
private abbrev q (x : B l n) : H l n := Quotient.mk' x

variable (M : Model)
private def act (s : Equiv.Perm (Fin l)) : BasedMap (level l) (level l) :=
  ⟨⟨M.a (permutation s), (M.v.continuous l l).comp (continuous_const.prodMk continuous_id)⟩,
    M.v.based _⟩

private abbrev T (s : Equiv.Perm (Fin l)) (n : ℕ) := piMap (act M s) n

private lemma mult (s t : Equiv.Perm (Fin l)) (x : H l n) :
    T M (s*t) n x = T M s n (T M t n x) := by
  refine Quotient.inductionOn x fun a => ?_
  apply congrArg (fun b : B l n => q b)
  apply GenLoop.ext
  intro w
  change (diagram M.a).act (permutation (t.trans s)) (a w) = _
  rw [Diagonal.permComp]
  exact M.v.composition _ _ _

private lemma ident (x : H l n) : T M 1 n x = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply congrArg (fun b : B l n => q b)
  apply GenLoop.ext
  intro w
  change (diagram M.a).act (permutation (Equiv.refl _)) (a w) = _
  rw [Diagonal.permId]
  exact M.v.identity _ _

private abbrev U (x : B l n) : B (l+1) (n+1) := up M.a M.v x

private lemma onto (hl : 0 < l) (x : H (l+1) (n+1)) :
    ∃ a : B l n, q (U M a) = x := by
  let e := stepEquiv (spectrum M.a M.v).obj M.pos l (n+2) hl
  obtain ⟨z,rfl⟩ := e.surjective x
  refine Quotient.inductionOn z fun a => ⟨a,?_⟩
  exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)

private lemma compA {a b c : ℕ} (j : J b c) (i : J a b) (x : level a) :
    M.a (compose j i) x = M.a j (M.a i x) := M.v.composition j i x

private lemma flip (hl : 0 < l) (x : H (l+2) (n+2)) :
    T M (front l) (n+2) x = x⁻¹ := by
  obtain ⟨b,rfl⟩ := onto M (Nat.succ_pos l) x
  obtain ⟨a,ha⟩ := onto M hl (q b)
  let E := stepEquiv (spectrum M.a M.v).obj M.pos (l+1) (n+2+1) (Nat.succ_pos l)
  have EU (c : B (l+1) (n+1)) : E (q c) = q (U M c) :=
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  have hb := congrArg E ha
  rw [EU, EU] at hb
  rw [← hb]
  let z := U M (U M a)
  have e (w) : mapLoop (act M (front l)) z w = z (w ∘ lastSwap (n+2)) := by
    cases w using Fin.snocCases with | _ w t =>
    cases w using Fin.snocCases with | _ w s =>
    change (diagram M.a).act (permutation (front l)) (z _) = _
    rw [times]
    unfold z U
    rw [up_apply,up_apply,up_apply,up_apply]
    change M.a (permutation (front l)) (M.a _ (M.a _ _)) = M.a _ (M.a _ _)
    rw [← compA M (circle (l+1) t) (circle l s),← compA M,← compA M,interchange]
  have E := KuCubeSigns.orientation (level (l+2)) (n+2+2) (lastSwap (n+2)) z
    (mapLoop (act M (front l)) z) e
  rw [lastSwap,Equiv.Perm.sign_swap (by simp)] at E
  exact E

private lemma arbitrary (hl : 0 < l) {i j : Fin (l+2)} (hij : i ≠ j)
    (x : H (l+2) (n+2)) : T M (Equiv.swap i j) (n+2) x = x⁻¹ := by
  obtain ⟨s,hs⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap
    (show (0 : Fin (l+2)) ≠ (0 : Fin (l+1)).succ by simp) hij)
  rw [← hs,mult,mult,flip M hl,map_inv,← mult,mul_inv_cancel,ident]

private lemma lift_act (i j : Fin l) (x : B l n) :
    U M (mapLoop (act M (Equiv.swap i j)) x) =
      mapLoop (act M (Equiv.swap i.succ j.succ)) (U M x) := by
  apply GenLoop.ext
  intro w
  cases w using Fin.snocCases with | _ w t =>
  change up M.a M.v _ _ = M.a (permutation _) (up M.a M.v x _)
  rw [up_apply,up_apply]
  change M.a _ (M.a (permutation (Equiv.swap i j)) _) = M.a _ (M.a _ _)
  rw [← compA M,← compA M,lift_swap]
  rfl

private lemma neg_cast {i j : ℕ} (hl : l=i) (hn : n=j) (x y : B l n)
    (e : q y = (q x)⁻¹) :
    Additive.ofMul (q (l := i) (n := j) (cast (congrArg₂ (fun a b => ↥(B a b)) hl hn) y)) =
    -Additive.ofMul (q (l := i) (n := j) (cast (congrArg₂ (fun a b => ↥(B a b)) hl hn) x)) := by
  subst i j
  exact congrArg Additive.ofMul e

private lemma neg_C (h : l ≤ n+2) (x y : B l n) (e : q y = (q x)⁻¹) :
    KuLevelSignsSpec.C M l n y h = -KuLevelSignsSpec.C M l n x h := by
  let d : ℤ := (n+2-l : ℕ)
  let S := spectrum M.a M.v
  let i := l - tailStart d
  have hl : l = tailStart d + i := by unfold i tailStart d; omega
  have hn : n = excessDegree d + i := by unfold i excessDegree tailStart d; omega
  let f := (colimit.ι (stablePiDiagram S.obj d) i).hom
  let g := (M.c (n+2-l)).comp f
  exact (congrArg g (neg_cast hl hn x y e)).trans (map_neg g _)

private lemma swap_C (h : l ≤ n+2) (i j : Fin l) (hij : i ≠ j) (x : B l n) :
    KuLevelSignsSpec.C M l n (mapLoop (act M (Equiv.swap i j)) x) h =
      -KuLevelSignsSpec.C M l n x h := by
  have hs (y : B l n) : KuLevelSignsSpec.C M (l+2) (n+2) (U M (U M y)) (by omega) =
      KuLevelSignsSpec.C M l n y h :=
    (suspension M (l+1) (n+1) (by omega) (U M y)).trans (suspension M l n h y)
  rw [← hs,← hs x,lift_act,lift_act]
  apply neg_C
  exact arbitrary M (n := n) (Nat.zero_le i.val |>.trans_lt i.isLt)
    ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hij)) (q (U M (U M x)))

theorem target : KuLevelSignsSpec.target := by
  intro M l n h s x y e
  induction s using Equiv.Perm.swap_induction_on generalizing y with
  | one =>
    have hy : y = x := by
      apply GenLoop.ext
      intro w
      rw [e]
      change M.a (permutation (Equiv.refl _)) (x w) = _
      rw [Diagonal.permId]
      exact M.v.identity _ _
    simp [hy]
  | swap_mul s i j hij ih =>
    let z := mapLoop (act M s) x
    have hy : y = mapLoop (act M (Equiv.swap i j)) z := by
      apply GenLoop.ext
      intro w
      rw [e]
      change M.a (permutation (s.trans (Equiv.swap i j))) (x w) = _
      rw [Diagonal.permComp,compA]
      rfl
    rw [hy,swap_C M h i j hij z,ih z (fun _ => rfl),map_mul,Equiv.Perm.sign_swap hij]
    simp

end IndexGeometry.TOP05.KuLevelSigns
