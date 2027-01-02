import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesWeights
open TriangleSpec JamesSplittingSpec JamesWeightsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable [Preadditive CatSp] {p : ℕ}

lemma localWedge {I : Type} {D : I → CatSp} {B : CatSp} (b : ∀ i, D i ⟶ B)
    (hb : IsColimit (Cofan.mk B b)) (h : ∀ i, Local p (D i)) : Local p B := by
  intro n hn
  have hi (i : I) : IsIso (n • 𝟙 (D i)) := h i n hn
  let g := Cofan.IsColimit.desc hb (fun i => inv (n • 𝟙 (D i)) ≫ b i)
  have hg (i) : b i ≫ g = inv (n • 𝟙 (D i)) ≫ b i := Cofan.IsColimit.fac hb _ i
  have nat (i) : b i ≫ (n • 𝟙 B) = (n • 𝟙 (D i)) ≫ b i := by
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]
  refine ⟨g,?_,?_⟩
  · apply Cofan.IsColimit.hom_ext hb
    intro i
    change b i ≫ _ = b i ≫ _
    rw [← Category.assoc,nat,Category.assoc,hg,IsIso.hom_inv_id_assoc,Category.comp_id]
  · apply Cofan.IsColimit.hom_ext hb
    intro i
    change b i ≫ _ = b i ≫ _
    rw [← Category.assoc,hg,Category.assoc,nat,IsIso.inv_hom_id_assoc,Category.comp_id]

lemma restrictFamily {I : Type} {j : I → ℕ} (hj : Function.Injective j)
    {A : ℕ → CatSp} {Z : CatSp}
    (hz : ∀ n, n ∉ Set.range j → Subsingleton (A n ⟶ Z)) :
    Function.Bijective (fun f : ∀ n, A n ⟶ Z => fun i => f (j i)) := by
  constructor
  · intro f g eq
    funext n
    by_cases hn : n ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hn
      exact congrFun eq i
    · exact (hz n hn).elim _ _
  · intro g
    have ex (n) : ∃ f : A n ⟶ Z, ∀ i, ∀ e : j i = n, e ▸ g i = f := by
      by_cases hn : n ∈ Set.range j
      · obtain ⟨k,rfl⟩ := hn
        refine ⟨g k,fun i e => ?_⟩
        obtain rfl := hj e
        rfl
      · exact ⟨0,fun i e => (hn ⟨i,e⟩).elim⟩
    choose f hf using ex
    exact ⟨f,funext fun i => (hf _ i rfl).symm⟩

omit [Preadditive CatSp] in
lemma wedgeBijective {I : Type} {D : I → CatSp} {B : CatSp} (b : ∀ i, D i ⟶ B)
    (hb : IsColimit (Cofan.mk B b)) (Z : CatSp) :
    Function.Bijective (fun f : B ⟶ Z => fun i => b i ≫ f) :=
  ⟨fun _ _ e => Cofan.IsColimit.hom_ext hb _ _ (fun i => congrFun e i),
   fun f => ⟨Cofan.IsColimit.desc hb f,funext fun i => Cofan.IsColimit.fac hb f i⟩⟩

lemma regroup {I : Type} {j : I → ℕ} (hj : Function.Injective j)
    {A : ℕ → CatSp} {D : I → Spc} {X W : CatSp}
    (a : ∀ n, A n ⟶ X) (ha : IsColimit (Cofan.mk X a))
    (hw : LocalizationAt p X W)
    (pair : ∀ i, LocalizationAt p (A (j i)) (L.obj (D i)))
    (drop : ∀ n, n ∉ Set.range j → ∀ Z, Local p Z → Subsingleton (A n ⟶ Z)) :
    ∃ u : ∀ i, L.obj (D i) ⟶ W, Nonempty (IsColimit (Cofan.mk W u)) := by
  obtain ⟨lw,w,hw⟩ := hw
  choose q hq using fun i => (pair i).2
  choose u hu using fun i => (hq i W lw).2 (a (j i) ≫ w)
  have universal (Z) (hz : Local p Z) :
      Function.Bijective (fun f : W ⟶ Z => fun i => u i ≫ f) := by
    have r := (restrictFamily (A := A) hj (fun n hn => drop n hn Z hz)).comp
      ((wedgeBijective a ha Z).comp (hw Z hz))
    have fac (i) (f : W ⟶ Z) : q i ≫ u i ≫ f = a (j i) ≫ w ≫ f := by
      rw [← Category.assoc, show q i ≫ u i = _ from hu i,Category.assoc]
    constructor
    · intro f g e
      apply r.1
      funext i
      exact (fac i f).symm.trans ((congrArg (q i ≫ ·) (congrFun e i)).trans (fac i g))
    · intro g
      obtain ⟨f,hf⟩ := r.2 (fun i => q i ≫ g i)
      exact ⟨f,funext fun i => (hq i Z hz).1 ((fac i f).trans (congrFun hf i))⟩
  obtain ⟨C,_,_,_,b,_,⟨hb⟩⟩ := Compactness.derivedWedge D
  let B := L.obj (convenientWedge C)
  obtain ⟨v,hv⟩ := (universal B (localWedge b hb (fun i => (pair i).1))).2 b
  let t := Cofan.IsColimit.desc hb u
  have ht (i) : b i ≫ t = u i := Cofan.IsColimit.fac hb u i
  have hv' (i) : u i ≫ v = b i := congrFun hv i
  refine ⟨u,⟨IsColimit.ofIsoColimit hb (Cofan.ext (show B ≅ W from ⟨t,v,?_,?_⟩) ht)⟩⟩
  · apply (wedgeBijective b hb B).1
    funext i
    change b i ≫ t ≫ v = b i ≫ 𝟙 B
    rw [← Category.assoc,ht,hv',Category.comp_id]
  · apply (universal W lw).1
    funext i
    change u i ≫ v ≫ t = u i ≫ 𝟙 W
    rw [← Category.assoc,hv',ht,Category.comp_id]

def weight (p : ℕ) (t : ℕ × Bool) := p*t.1 + if t.2 then 1 else 0

omit [Preadditive CatSp] in
theorem weight_injective (hp : p.Prime) : Function.Injective (weight p) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have lo := hp.two_le
  have hi : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.mul_le_mul_left p lt
      rw [Nat.mul_succ] at this
      simp only [weight] at h
      split_ifs at h <;> omega
    · exact eq
    · have := Nat.mul_le_mul_left p gt
      rw [Nat.mul_succ] at this
      simp only [weight] at h
      split_ifs at h <;> omega
  subst j
  cases b <;> cases c <;> simp_all [weight]

omit [Preadditive CatSp] in
theorem weight_range (n : ℕ) (h : n % p ≤ 1) : n ∈ Set.range (weight p) := by
  have := Nat.mod_add_div n p
  refine ⟨(n/p,decide (n%p = 1)),?_⟩
  simp only [weight,decide_eq_true_eq]
  split <;> omega
lemma local_inverse {Z : CatSp} (hz : Local p Z) (T : CatSp ≌ CatSp) :
    Local p (T.inverse.obj Z) := by
  intro n hn
  have := Telescope.additiveEquiv T.symm
  have := hz n hn
  have he : T.symm.functor.map (n • 𝟙 Z) = n • 𝟙 (T.inverse.obj Z) := by
    rw [Functor.map_nsmul,T.symm.functor.map_id]; rfl
  rw [← he]
  infer_instance
lemma local_iso {X Y : CatSp} (e : X ≅ Y) (h : Local p Y) : Local p X := by
  intro n hn
  have := h n hn
  have eq : n • 𝟙 X = e.hom ≫ (n • 𝟙 Y) ≫ e.inv := by
    rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Iso.hom_inv_id]
  rw [eq]
  infer_instance
lemma localization_iso {X Y X' Y' : CatSp} (s : X' ≅ X) (t : Y' ≅ Y)
    (h : LocalizationAt p X Y) : LocalizationAt p X' Y' := by
  obtain ⟨hl,f,hf⟩ := h
  refine ⟨local_iso t hl,s.hom ≫ f ≫ t.inv,fun Z hz => ?_⟩
  constructor
  · intro g k e
    simp only [Category.assoc] at e
    exact (cancel_epi t.inv).mp ((hf Z hz).1 ((cancel_epi s.hom).mp e))
  · intro g
    obtain ⟨k,hk⟩ := (hf Z hz).2 (s.inv ≫ g)
    change f ≫ k = _ at hk
    exact ⟨t.hom ≫ k,by simp only [Category.assoc,Iso.inv_hom_id_assoc,hk,Iso.hom_inv_id_assoc]⟩

lemma localization_equivalence {X Y : CatSp} (T : CatSp ≌ CatSp)
    (h : LocalizationAt p X Y) :
    LocalizationAt p (T.functor.obj X) (T.functor.obj Y) := by
  obtain ⟨hl,f,hf⟩ := h
  refine ⟨local_inverse hl T.symm,T.functor.map f,fun Z hz => ?_⟩
  let adj := T.toAdjunction
  have bij := hf _ (local_inverse hz T)
  constructor
  · intro g k he
    apply (adj.homEquiv Y Z).injective
    apply bij.1
    exact (adj.homEquiv_naturality_left f g).symm.trans
      ((congrArg (adj.homEquiv X Z) he).trans (adj.homEquiv_naturality_left f k))
  · intro g
    obtain ⟨k,hk⟩ := bij.2 (adj.homEquiv X Z g)
    refine ⟨(adj.homEquiv Y Z).symm k,?_⟩
    apply (adj.homEquiv X Z).injective
    rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply]
    exact hk

open JointGeometry.StableModels.SuspensionGeometry.Specs
omit [Preadditive CatSp] in
lemma shifted_succ (n : ℕ) (X : Spc) :
    convenientShift ((n+1 : ℕ) : ℤ) X = forwardShiftFunctor.obj (convenientShift n X) := by
  have ext (U V : Spc) (h : U.obj = V.obj) : U = V := by cases U; cases V; congr
  apply ext
  exact Function.iterate_succ_apply' forwardShift n X.obj

lemma localization_shift {X Y : Spc} (h : LocalizationAt p (L.obj X) (L.obj Y)) (m : ℕ) :
    LocalizationAt p (susp m X) (susp m Y) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨T,_,⟨e⟩⟩ := Triangles.suspensionEquivalence.{0}
    unfold susp
    rw [shifted_succ,shifted_succ]
    exact localization_iso (e.app _) (e.app _) (localization_equivalence T ih)
omit [Preadditive CatSp] in
lemma shift_add (m l : ℕ) (E : Spc) :
    susp m (convenientShift l E) = susp (m+l) E := by
  apply congrArg L.obj
  have ext (U V : Spc) (h : U.obj = V.obj) : U = V := by cases U; cases V; congr
  apply ext
  exact (Function.iterate_add_apply forwardShift m l E.obj).symm

def P (r n : ℕ) (h : IsCGWH (power n r)) : Spc :=
  Sequential.suspensionSpectrumOf ⟨power n r,h⟩

def Inverts (p : ℕ) {A B : CatSp} (f : A ⟶ B) :=
  ∀ Z, Local p Z → Function.Bijective (fun g : B ⟶ Z => f ≫ g)

lemma along {A B C : CatSp} {f : A ⟶ B} (hf : Inverts p f)
    (h : LocalizationAt p A C) : LocalizationAt p B C := by
  obtain ⟨lc,g,hg⟩ := h
  obtain ⟨k,hk⟩ := (hf C lc).2 g
  change f ≫ k = g at hk
  subst g
  refine ⟨lc,k,fun Z hz => ⟨?_,?_⟩⟩
  · intro x y e
    apply (hg Z hz).1
    exact (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) e).trans (Category.assoc _ _ _).symm)
  · intro x
    obtain ⟨y,hy⟩ := (hg Z hz).2 (f ≫ x)
    exact ⟨y,(hf Z hz).1 ((Category.assoc _ _ _).symm.trans hy)⟩

def Comparison (p r : ℕ) (h : ∀ n, IsCGWH (power n r)) : Prop :=
  (∀ n, 1 < n % p → ∀ Z, Local p Z → Subsingleton (L.obj (P r n (h n)) ⟶ Z)) ∧
  ∀ i, ∃ f : susp r (P r (p*i) (h _)) ⟶ L.obj (P r (p*i+1) (h _)), Inverts p f

omit [Preadditive CatSp] in
theorem assemble
    (compare : ∀ [Preadditive CatSp] (p m : ℕ), p.Prime → 1 ≤ m →
      ∀ h, Comparison p (2*m-1) h) : JamesWeightsSpec.result := by
  intro inst p m hp hm d h l ha W hw E he
  obtain ⟨drop,pair⟩ := compare p m hp hm h
  obtain ⟨a,⟨ha⟩⟩ := ha
  obtain ⟨_,hw⟩ := hw
  let D (t : ℕ × Bool) := convenientShift
    ((t.1*(p*d-2) + if t.2 then d-1 else 0 : ℕ) : ℤ) (E t.1)
  refine regroup (D := D) (weight_injective hp) a ha hw ?_ ?_
  · rintro ⟨i,b⟩
    obtain ⟨_,hi⟩ := he i
    cases b
    · exact hi
    · obtain ⟨f,hf⟩ := pair i
      change LocalizationAt p _ (susp (i*(p*d-2) + (d-1)) (E i))
      rw [Nat.add_comm,← shift_add]
      exact along hf (localization_shift (X := P (d-1) (p*i) (h _))
        (Y := convenientShift (i*(p*d-2) : ℕ) (E i)) hi (d-1))
  · intro n hn
    exact drop n (lt_of_not_ge fun e => hn (weight_range n e))

namespace Insertion
omit [Preadditive CatSp]
open Topology
variable {n r : ℕ}

def right (z : ℝ × ℝ) := (Real.exp z.1,z.2)

lemma right_inj : Function.Injective right := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  simpa [right,Real.exp_eq_exp] using e

def sites (z : Sites n) : Sites (n+1) :=
  ⟨Fin.cons (0,0) (right ∘ z.val), Fin.cons_injective_of_injective
    (by rintro ⟨i,e⟩; exact (Real.exp_pos (z.val i).1).ne' (congrArg Prod.fst e))
    (right_inj.comp z.property)⟩

def perm (s : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cons 0 (Fin.succ ∘ s))
    (Finite.injective_iff_bijective.mp (Fin.cons_injective_of_injective
      (by rintro ⟨i,h⟩; exact Fin.succ_ne_zero _ h) (Fin.succ_injective n |>.comp s.injective)))

lemma cons_perm {A : Type} (a : A) (x : Fin n → A) (s : Equiv.Perm (Fin n)) :
    (Fin.cons a x : Fin (n+1) → A) ∘ perm s = Fin.cons a (x ∘ s) := by
  funext i
  change (Fin.cons a x : Fin (n+1) → A) ((Fin.cons 0 (Fin.succ ∘ s) : Fin (n+1) → Fin (n+1)) i) = _
  cases i using Fin.cases <;> simp

lemma continuous_sites : Continuous (sites (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simp; exact continuous_const
  · rename_i j
    have h : Continuous (fun z : Sites n => z.val j) := (continuous_apply j).comp continuous_subtype_val
    simp [right]; exact ⟨Real.continuous_exp.comp h.fst,h.snd⟩

open scoped unitInterval
open P202Specs.Topology

def cubeEval : (r : ℕ) → (X : BasedSpace.{0}) → UnitCube r → X → suspension^[r] X
  | 0,_,_,x => x
  | r+1,X,t,x => cubeEval r (suspension X) (fun i => t i.succ) (suspMk X (t 0) x)

/-- Factor a family on a cube through the iterated reduced suspension. -/
lemma cubeDesc (r : ℕ) (X : BasedSpace.{0}) :
    let eval := cubeEval r X
    Function.Surjective (Function.uncurry eval) ∧
    ∀ (Y : BasedSpace.{0}) (f : C(UnitCube r × X,Y)),
      (∀ t x, t ∈ CubeBoundary r ∨ x = X.point → f (t,x) = Y.point) →
      ∃ g : BasedMap (suspension^[r] X) Y, ∀ t x, g (eval t x) = f (t,x) := by
  induction r generalizing X with
  | zero =>
    refine ⟨fun x => ⟨(default,x),rfl⟩,fun Y f h =>
      ⟨⟨⟨fun x => f (default,x),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        h _ _ (.inr rfl)⟩,fun t x => ?_⟩⟩
    exact congrArg (fun u => f (u,x)) (Subsingleton.elim _ _)
  | succ r ih =>
    simp only [cubeEval,Function.iterate_succ_apply]
    obtain ⟨sur,desc⟩ := ih (suspension X)
    constructor
    · intro y
      obtain ⟨⟨t,z⟩,rfl⟩ := sur y
      induction z using Quot.ind with
      | _ p =>
        refine ⟨(Fin.cons p.1 t,p.2),?_⟩
        simp [Function.uncurry,suspMk]
    intro Y f h
    let F (t : UnitCube r) (u : I × X) := f (Fin.cons u.1 t,u.2)
    have hc : Continuous (Function.uncurry F) := by
      apply f.continuous.comp
      refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd.snd
      cases i using Fin.cases <;> simp <;> fun_prop
    have hb (t : UnitCube r) (u : I × X) (e : u.1 = 0 ∨ u.1 = 1 ∨ u.2 = X.point) :
        F t u = Y.point := by
      apply h
      rcases e with e|e|e
      · exact Or.inl ⟨0,Or.inl (by simpa using e)⟩
      · exact Or.inl ⟨0,Or.inr (by simpa using e)⟩
      · exact Or.inr e
    let G (t : UnitCube r) : BasedMap (suspension X) Y :=
      suspDesc ⟨F t,hc.comp (continuous_const.prodMk continuous_id)⟩ (hb t)
    have hg : Continuous (fun p : UnitCube r × suspension X => G p.1 p.2) := by
      have q : IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) := isQuotientMap_quot_mk
      apply q.continuous_lift_prod_right
      exact hc
    have hp (t : UnitCube r) (z : suspension X) (e : t ∈ CubeBoundary r ∨ z = (suspension X).point) :
        G t z = Y.point := by
      rcases e with ⟨i,hi⟩|rfl
      · induction z using Quot.ind with
        | _ u =>
          change F t u = _
          apply h
          exact Or.inl ⟨i.succ,by simpa using hi⟩
      · exact (G t).point_eq
    obtain ⟨g,hg'⟩ := desc Y ⟨_,hg⟩ hp
    refine ⟨g, fun t x => ?_⟩
    rw [hg']
    change f (Fin.cons (t 0) (fun i => t i.succ),x) = f (t,x)
    congr 2
    funext i
    cases i using Fin.cases <;> simp

open IndexGeometry.TOP05.Sequential (suspensionSpectrumOf)
lemma shifted_free (X : Spaces.Objects.{0}) (n : ℕ) :
    let E := (convenientShift n (suspensionSpectrumOf X)).obj
    E.stage 0 = suspension^[n] X.val ∧ ∀ j, Triangles.invertible (E.structureMap j) := by
  have all (m j : ℕ) :
      let E := (convenientShift m (suspensionSpectrumOf X)).obj
      E.stage j = (suspensionSpectrum X.val).stage (j+m) ∧
        Triangles.invertible (E.structureMap j) := by
    induction m generalizing j with
    | zero => exact ⟨rfl,BasedMap.id _,fun _ => rfl,fun _ => rfl⟩
    | succ m ih =>
      rw [shifted_succ]
      have eq : j+(m+1) = j+1+m := by omega
      rw [eq]
      exact ih (j+1)
  have stage (m : ℕ) : (suspensionSpectrum X.val).stage m = suspension^[m] X.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg suspension ih
  exact ⟨(all n 0).1.trans (by rw [zero_add,stage]),fun j => (all n j).2⟩

lemma free_shift_iso {X Y : Spaces.Objects.{0}} {m : ℕ}
    (e : Y.val ≃ₜ (suspension^[m] X.val))
    (he : e Y.val.point = (suspension^[m] X.val).point) :
    Nonempty (L.obj (suspensionSpectrumOf Y) ≅ susp m (suspensionSpectrumOf X)) := by
  let E := convenientShift m (suspensionSpectrumOf X)
  obtain ⟨h,hs⟩ := shifted_free X m
  have w : ∃ b : BasedMap Y.val (E.obj.stage 0), Triangles.invertible b := by
    change E.obj.stage 0 = _ at h
    rw [h]
    exact ⟨⟨⟨e,e.continuous⟩,he⟩,⟨⟨e.symm,e.symm.continuous⟩,
      by rw [← he]; exact e.symm_apply_apply _⟩,e.left_inv,e.right_inv⟩
  obtain ⟨b,hb⟩ := w
  let f := JointGeometry.StableModels.Specs.suspensionSpectrumExtension (E := E.obj) b
  have hf : IsIso f := Triangles.free_iso b hb hs
  exact ⟨L.mapIso (Triangles.liftIso (A := suspensionSpectrumOf Y) (B := E) f hf)⟩

lemma iterCG (X : BasedSpace.{0}) (h : IsCGWH X) (r : ℕ) : IsCGWH (suspension^[r] X) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact suspension_isCGWH _ ih

end Insertion

end IndexGeometry.TOP05.JamesWeights

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace IndexGeometry.TOP05.JamesWeights.Columns

variable {R : Type} [CommRing R]

/-- Alternating insertion of a singleton, dual to the shuffle product. -/
def sh (f : Co R) : Co R
  | [] => f [0]
  | a::l => f (0::a::l) - sh (pre a f) l

/-- Prepending a singleton in the complex dual to the merging differential. -/
def left (f : Co R) : Co R
  | 0::l => f l
  | _ => 0

def lower (a : ℕ) (f : Co R) : Co R :=
  match a with
  | 0 => 0
  | a+1 => pre a f

/-- Differentiate a column by lowering its size by one. Insert a singleton at
all cuts to its right, with the alternating sign of the cut. -/
def H (f : Co R) : Co R
  | [] => 0
  | a::l => sh (lower a f) l - H (pre a f) l

lemma sh_sub (f g : Co R) (l) : sh (f-g) l = sh f l - sh g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [sh,show pre a (f-g) = pre a f - pre a g from rfl,ih,Pi.sub_apply]
    ring

lemma sh_mul (c : R) (f : Co R) (l) : sh (c • f) l = c * sh f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [sh,show pre a (c • f) = c • pre a f from rfl,ih,Pi.smul_apply,smul_eq_mul]
    ring

@[simp] lemma sh_zero (l) : sh (0 : Co R) l = 0 := by
  simpa using sh_mul (0 : R) (0 : Co R) l

lemma H_sub (f g : Co R) (l) : H (f-g) l = H f l - H g l := by
  induction l generalizing f g with
  | nil => simp [H]
  | cons a l ih =>
    have lo : lower a (f-g) = lower a f - lower a g := by cases a <;> simp [lower]; rfl
    rw [H,H,H,lo,sh_sub,show pre a (f-g) = pre a f - pre a g from rfl,ih]
    ring

lemma H_mul (c : R) (f : Co R) (l) : H (c • f) l = c * H f l := by
  induction l generalizing f with
  | nil => simp [H]
  | cons a l ih =>
    have lo : lower a (c • f) = c • lower a f := by cases a <;> simp [lower]; rfl
    rw [H,H,lo,sh_mul,show pre a (c • f) = c • pre a f from rfl,ih]
    ring

lemma pre_d (a : ℕ) (f : Co R) : pre a (d f) = merge a f - d (pre a f) := by
  funext l; simp [pre,d]

lemma pre_sh (a : ℕ) (f : Co R) : pre a (sh f) = pre a (pre 0 f) - sh (pre a f) := by
  funext l; simp [pre,sh]

lemma pre_H (a : ℕ) (f : Co R) : pre a (H f) = sh (lower a f) - H (pre a f) := by
  funext l; simp [pre,H]

lemma pre_merge (a b : ℕ) (f : Co R) :
    pre b (merge a f) = (bin a b : R) • pre (a+b+1) f := by
  funext l; simp [pre,merge]

lemma d_sub (f g : Co R) (l) : d (f-g) l = d f l - d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons a l ih =>
    rw [d,d,d,show pre a (f-g) = pre a f - pre a g from rfl,ih]
    cases l <;> simp [merge] <;> ring_nf

@[simp] lemma bin_zero (a : ℕ) : (bin a 0 : R) = (a+2 : ℕ) := by
  unfold bin
  rw [Nat.choose_symm_of_eq_add (b := 1) rfl,Nat.choose_one_right]

@[simp] lemma zero_bin (a : ℕ) : (bin 0 a : R) = (a+2 : ℕ) := by
  simp [bin]; ring

lemma sh_merge (a : ℕ) (f : Co R) (l) :
    sh (merge a f) l = (a+2 : ℕ) * f ((a+1)::l) -
    merge a (pre 0 f) l + merge a (sh f) l := by
  cases l with
  | nil => simp [sh,merge]
  | cons b l =>
    rw [sh,pre_merge,sh_mul]
    simp only [merge,bin_zero,Nat.add_zero,sh,pre]
    ring

lemma d_sh (f : Co R) (l) : d (sh f) l + sh (d f) l = 0 := by
  induction l generalizing f with
  | nil => simp [d,sh,merge]
  | cons a l ih =>
    rw [d,pre_sh,d_sub,sh,pre_d,sh_sub,sh_merge,d]
    rw [d]
    simp only [merge,zero_bin,zero_add]
    linear_combination ih (pre a f)

lemma pascal (a b : ℕ) : (bin (a+1) (b+1) : R) = bin a (b+1) + bin (a+1) b := by
  unfold bin
  rw [← Nat.cast_add, show a+1+1+(b+1+1) = (a+1+(b+1+1))+1 by omega,
    show a+1+1+(b+1) = a+1+(b+1+1) by omega, Nat.choose_succ_succ']

def extra (a : ℕ) (f : Co R) : Co R :=
  match a with
  | 0 => 0
  | a+1 => merge a f

lemma lower_d (a : ℕ) (f : Co R) :
    lower a (d f) = extra a f - d (lower a f) := by
  cases a
  · have hz : d (0 : Co R) = 0 := by
      funext l; simpa using d_sub (0 : Co R) 0 l
    simp [lower,extra,hz]
  · exact pre_d _ _

lemma bin_succ_zero (a : ℕ) : (bin (a+1) 0 : R) = bin a 0 + 1 := by
  simp; ring

lemma bin_zero_succ (a : ℕ) : (bin 0 (a+1) : R) = bin 0 a + 1 := by
  simp; ring

lemma comm (a : ℕ) (f : Co R) (l) :
    merge a (H f) l - H (merge a f) l + sh (extra a f) l - left (sh (pre a f)) l =
    (a+1 : ℕ) * f (a::l) - left (sh f) (a::l) := by
  cases l with
  | nil => cases a <;> simp [merge,H,extra,sh,left]; ring
  | cons b l =>
    rw [H,pre_merge,H_mul,merge,H]
    cases a <;> cases b
    · rw [show extra 0 f = 0 from rfl, sh_zero]; simp [lower,left,sh]; ring
    · rw [show extra 0 f = 0 from rfl, sh_zero]
      simp only [lower,left,pre_merge,sh_mul,bin_zero_succ,sh, Nat.zero_add, Nat.cast_one]
      ring
    · rw [show extra _ f = merge _ f from rfl,sh_merge]
      simp only [lower,merge,left,sh_zero,sh,Nat.add_zero,pre,bin_succ_zero]
      ring
    · rename_i a b
      rw [show extra (a+1) f = merge a f from rfl,sh_merge]
      simp only [lower,pre_merge,sh_mul,merge,left,sh,pre,pascal a b,
        show a+1+b = a+(b+1) by omega]
      ring

/-- The weight operator is homotopic to prepending after alternating deletion.
The missing term at size one in the lowering operation gives the correction. -/
theorem homotopy (f : Co R) (l) :
    d (H f) l + H (d f) l = (wt l : R) * f l - left (sh f) l := by
  induction l generalizing f with
  | nil => simp [d,H,wt,left]
  | cons a l ih =>
    rw [d,pre_H,d_sub,H,lower_d,sh_sub,pre_d,H_sub,wt,Nat.cast_add]
    have e := ih (pre a f)
    change _ = _ * f (a::l) - _ at e
    linear_combination e + comm a f l - d_sh (lower a f) l

lemma sh_sq (f : Co R) (l) : sh (sh f) l = 0 := by
  induction l generalizing f with
  | nil => simp [sh,pre]
  | cons a l ih =>
    rw [sh,pre_sh,sh_sub,ih,sh,sh]
    simp [pre]

lemma sh_left (f : Co R) (l) : sh (left f) l = f l - left (sh f) l := by
  cases l with
  | nil => simp [sh,left]
  | cons a l =>
    rw [sh]
    cases a
    · rw [show pre 0 (left f) = f from rfl]; rfl
    · rename_i a
      rw [show pre (a+1) (left f) = 0 from rfl,sh_zero]; rfl

lemma d_zero (l) : d (0 : Co R) l = 0 := by simpa using d_sub (0 : Co R) 0 l

lemma d_left (f : Co R) (l) : d (left f) l = - left (d f) l := by
  cases l with
  | nil => simp [d,left]
  | cons a l =>
    have h : merge a (left f) l = 0 := by cases l <;> simp [merge,left]
    rw [d,h,zero_sub]
    cases a
    · rfl
    · rename_i a
      rw [show pre (a+1) (left f) = 0 from rfl,d_zero]; rfl

lemma H_zero (l) : H (0 : Co R) l = 0 := by simpa using H_sub (0 : Co R) 0 l

lemma d_mul (c : R) (f : Co R) (l) : d (c • f) l = c * d f l := by
  induction l generalizing f with
  | nil => simp [d]
  | cons a l ih =>
    rw [d,d,show pre a (c • f) = c • pre a f from rfl,ih]
    cases l <;> simp [merge]; ring

lemma bin_assoc (a b c : ℕ) :
    (bin a b : R) * bin (a+b+1) c = bin b c * bin a (b+c+1) := by
  have t := Nat.choose_mul (n := a+1+(b+1)+(c+1)) (k := a+1+(b+1))
    (s := a+1) (by omega)
  rw [show a+1+(b+1)+(c+1)-(a+1) = b+1+(c+1) by omega,
    show a+1+(b+1)-(a+1) = b+1 by omega] at t
  unfold bin
  rw [← Nat.cast_mul,← Nat.cast_mul,
    show a+b+1+1 = a+1+(b+1) by omega,
    show a+1+(b+c+1+1) = a+1+(b+1)+(c+1) by omega,
    Nat.mul_comm, t, Nat.mul_comm]

lemma d_merge (a : ℕ) (f : Co R) (l) : d (merge a f) l = merge a (d f) l := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [d,pre_merge,d_mul,merge,d,mul_sub]
    congr 1
    cases l with
    | nil => simp [merge]
    | cons c l =>
      simp only [merge,← mul_assoc,bin_assoc,show a+(b+c+1)+1 = a+b+1+c+1 by omega]

theorem d_sq (f : Co R) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [d,pre_d,d_sub,d_merge,ih,Pi.zero_apply,sub_zero,sub_self,Pi.zero_apply]

lemma d_neg (f : Co R) : d (-f) = -d f := by
  funext l
  simpa [d_zero] using d_sub 0 f l

lemma left_sub (f g : Co R) : left (f-g) = left f - left g := by
  funext l
  rcases l with _|⟨_|a,l⟩ <;> simp [left]

lemma sh_support (f : Co R) (l) (h : sh f l ≠ 0) :
    ∃ t, wt t = wt l + 1 ∧ t.length = l.length + 1 ∧ f t ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨[0],rfl,rfl,h⟩
  | cons a l ih =>
    by_cases he : f (0::a::l) = 0
    · rw [sh,he,zero_sub,neg_ne_zero] at h
      obtain ⟨t,hw,hl,ht⟩ := ih _ h
      exact ⟨a::t,by simp [wt,hw,add_assoc],by simp [hl],ht⟩
    · exact ⟨0::a::l,by simp [wt,add_comm],rfl,he⟩

/-- Length is integer-valued to include the zero groups outside the cell range. -/
def Coc (R : Type) [CommRing R] (n : ℕ) (k : ℤ) :=
  { f : Co R // d f = 0 ∧ ∀ l, f l ≠ 0 → wt l = n ∧ (l.length : ℤ) = k }

variable {n : ℕ} {k : ℤ}

def raise (f : Coc R n k) : Coc R (n+1) (k+1) := by
  refine ⟨left f.val,?_,?_⟩
  · funext l
    rw [d_left,f.property.1]
    rcases l with _|⟨_|a,l⟩ <;> simp [left]
  · rintro (_|⟨_|a,l⟩) h
    · exact (h rfl).elim
    · obtain ⟨e,b⟩ := f.property.2 l h
      simp [wt,e,b,add_comm]
    · exact (h rfl).elim

def remove (f : Coc R (n+1) (k+1)) : Coc R n k := by
  refine ⟨sh f.val,?_,?_⟩
  · funext l
    simpa [f.property.1] using d_sh f.val l
  · intro l h
    obtain ⟨t,hw,hl,ht⟩ := sh_support _ _ h
    obtain ⟨e,b⟩ := f.property.2 t ht
    constructor <;> omega

def rel (R : Type) [CommRing R] (n : ℕ) (k : ℤ) : Setoid (Coc R n k) where
  r f g := ∃ b : Co R, f.val - g.val = d b
  iseqv := by
    refine ⟨fun f => ⟨0,by rw [sub_self]; exact (funext d_zero).symm⟩,?_,?_⟩
    · rintro f g ⟨b,h⟩
      exact ⟨-b,by rw [d_neg,← h, neg_sub]⟩
    · rintro f g q ⟨b,h⟩ ⟨c,hc⟩
      refine ⟨b - -c,?_⟩
      rw [show d (b - -c) = d b - d (-c) from funext (d_sub _ _),d_neg,← h,← hc]
      abel

abbrev GroupAt (R : Type) [CommRing R] (n : ℕ) (k : ℤ) := Quotient (rel R n k)

def up : GroupAt R n k → GroupAt R (n+1) (k+1) :=
  Quotient.map raise (by
    rintro f g ⟨b,h⟩
    refine ⟨-left b,?_⟩
    change left f.val - left g.val = _
    rw [← left_sub,h,d_neg]
    funext l
    simp [d_left])

def down : GroupAt R (n+1) (k+1) → GroupAt R n k :=
  Quotient.map remove (by
    rintro f g ⟨b,h⟩
    refine ⟨-sh b,?_⟩
    change sh f.val - sh g.val = _
    rw [← show sh (f.val-g.val) = sh f.val - sh g.val from funext (sh_sub _ _),h,d_neg]
    funext l
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact d_sh b l))

lemma coc_homotopy (f : Coc R n k) :
    d (H f.val) = (n : R) • f.val - left (sh f.val) := by
  funext l
  have h := homotopy f.val l
  rw [f.property.1,H_zero,add_zero] at h
  rw [h,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : f.val l = 0
  · simp [he]
  · rw [(f.property.2 l he).1]

lemma project (f : Co R) : left (sh (left (sh f))) = left (sh f) := by
  have e : sh (left (sh f)) = sh f := by
    funext l
    rw [sh_left,show sh (sh f) = 0 from funext (sh_sq f)]
    rcases l with _|⟨_|a,l⟩ <;> simp [left]
  rw [e]

/-- Since the correction is idempotent, weight times weight minus one kills
each class. This formula is integral. -/
lemma annihilate (f : Coc R n k) :
    d (((n : R)-1) • H f.val - -left (sh (H f.val))) =
      (((n : R)-1) * (n : R)) • f.val := by
  let P : Co R → Co R := fun g => left (sh g)
  have hp (g : Co R) : d (P g) = P (d g) := by
    have e : d (sh g) = -sh (d g) := by
      funext l; exact eq_neg_of_add_eq_zero_left (d_sh g l)
    funext l
    unfold P
    rw [d_left,e]
    rcases l with _|⟨_|a,l⟩ <;> simp [left]
  have h : P (d (H f.val)) = (n : R) • P f.val - P f.val := by
    rw [coc_homotopy f]
    unfold P
    rw [show ∀ a b : Co R, sh (a-b) = sh a - sh b from fun a b => funext (sh_sub a b),
      left_sub,project]
    congr 1
    rw [show sh ((n : R) • f.val) = (n : R) • sh f.val from funext (sh_mul _ _)]
    funext l
    rcases l with _|⟨_|a,l⟩ <;> simp [left]
  change d (_ - -(P (H f.val))) = _
  rw [show ∀ a b : Co R, d (a-b) = d a - d b from fun a b => funext (d_sub a b),
    d_neg,hp,h]
  funext l
  simp only [Pi.sub_apply,Pi.neg_apply,d_mul,coc_homotopy f,Pi.smul_apply,smul_eq_mul,P]
  ring

theorem finite_group [Finite R] : Finite (GroupAt R n k) := by
  have : Finite {l // wt l = n} := finite_words n
  let restrict (f : Coc R n k) (l : {l // wt l = n}) := f.val l.val
  have : Finite (Coc R n k) := by
    apply Finite.of_injective restrict
    intro f g e
    apply Subtype.ext
    funext l
    by_cases h : wt l = n
    · exact congrFun e ⟨l,h⟩
    · have z (x : Coc R n k) : x.val l = 0 :=
        by_contra fun hx => h (x.property.2 l hx).1
      rw [z f,z g]
  exact Quotient.finite _

/-- On a fixed bidegree, only the preceding length and same weight contribute
to a coboundary. In particular no infinite sums enter the quotient. -/
lemma d_local (f g : Co R) (l : List ℕ)
    (h : ∀ t, wt t = wt l → t.length + 1 = l.length → f t = g t) :
    d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [d,d,ih (pre a f) (pre a g) (by
      intro t hw ht
      exact h (a::t) (by simp [wt,hw]) (by simp [ht]))]
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [merge]
      rw [h ((a+b+1)::l) (by simp only [wt]; omega) rfl]

lemma homogeneous_boundary (f g : Coc R n k) (h : (rel R n k).r f g) :
    ∃ b : Co R, f.val - g.val = d b ∧
      ∀ l, b l ≠ 0 → wt l = n ∧ (l.length : ℤ) = k-1 := by
  obtain ⟨b,hb⟩ := h
  let c : Co R := fun l => if wt l = n ∧ (l.length : ℤ) = k-1 then b l else 0
  refine ⟨c,?_,fun l hl => by by_contra he; exact hl (ite_eq_right he)⟩
  funext l
  by_cases e : wt l = n ∧ (l.length : ℤ) = k
  · rw [hb]
    apply d_local
    intro t hw ht
    exact (ite_eq_left (show wt t = n ∧ (t.length : ℤ) = k-1 by omega)).symm
  · have z (x : Coc R n k) : x.val l = 0 := by_contra fun hx => e (x.property.2 l hx)
    rw [Pi.sub_apply,z f,z g,sub_self,← d_zero]
    apply d_local
    intro t hw ht
    exact (ite_eq_right (show ¬(wt t = n ∧ (t.length : ℤ) = k-1) by omega)).symm

variable {R : Type} [CommRing R] {n p : ℕ} {k : ℤ}

lemma left_mul (a : R) (f : Co R) : left (a • f) = a • left f := by
  funext l
  rcases l with _|⟨_|b,l⟩ <;> simp [left]

def scale (a : R) (f : Coc R n k) : Coc R n k :=
  ⟨a • f.val,by
    funext l
    rw [d_mul,f.property.1,Pi.zero_apply,mul_zero],
    fun l h => f.property.2 l (fun e => h (by simp [e]))⟩

lemma unit_boundary {a : R} (ha : IsUnit a) {f b : Co R} (e : a • f = d b) :
    ∃ c, f = d c := by
  obtain ⟨u,rfl⟩ := ha
  refine ⟨(↑u⁻¹ : R) • b,?_⟩
  funext l
  rw [d_mul,← e,Pi.smul_apply,smul_eq_mul,← mul_assoc,Units.inv_mul,one_mul]

lemma up_injective (hu : IsUnit (1 - (n : R))) :
    Function.Injective (up (R := R) (n := n) (k := k)) := by
  intro x y e
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  obtain ⟨b,hb⟩ := Quotient.exact (show Quotient.mk (rel _ _ _) (raise f) =
    Quotient.mk (rel _ _ _) (raise g) from e)
  change left f.val - left g.val = d b at hb
  apply Quotient.sound
  apply unit_boundary hu (b := -(sh b) - (H f.val - H g.val))
  have e' (z : Coc R n k) : sh (left z.val) = (1-(n : R)) • z.val + d (H z.val) := by
    rw [coc_homotopy]
    funext l
    simp only [sh_left,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have u : sh (left f.val) - sh (left g.val) = d (-(sh b)) := by
    rw [← show sh (left f.val - left g.val) = sh (left f.val) - sh (left g.val) from funext (sh_sub _ _),hb,d_neg]
    funext l
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact d_sh b l)
  rw [e',e'] at u
  rw [show ∀ v w : Co R, d (v-w) = d v - d w from fun v w => funext (d_sub v w),
    show d (H f.val - H g.val) = d (H f.val) - d (H g.val) from funext (d_sub _ _),
    ← u,smul_sub]
  abel

lemma up_surjective (hu : IsUnit ((n : R) + 1)) :
    Function.Surjective (up (R := R) (n := n) (k := k)) := by
  obtain ⟨u,hu⟩ := hu
  intro y
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  refine ⟨Quotient.mk _ (scale (↑u⁻¹ : R) (remove g)),?_⟩
  apply Quotient.sound
  refine ⟨-((↑u⁻¹ : R) • H g.val),?_⟩
  change left ((↑u⁻¹ : R) • sh g.val) - g.val = _
  rw [left_mul,d_neg,
    show d ((↑u⁻¹ : R) • H g.val) = (↑u⁻¹ : R) • d (H g.val) from funext (d_mul _ _),
    coc_homotopy,Nat.cast_add,Nat.cast_one,← hu,smul_sub,smul_smul,Units.inv_mul,one_smul,neg_sub]

def LocalCoefficients (p : ℕ) (R : Type) [CommRing R] :=
  ∀ a : ℕ, ¬ p ∣ a → IsUnit (a : R)

lemma local_pairing (h : LocalCoefficients p R) (hp : p.Prime) (i : ℕ) :
    Function.Bijective (up (R := R) (n := p*i) (k := k)) := by
  have nd := (Nat.Prime.not_dvd_one hp)
  constructor
  · apply up_injective
    by_cases e : i = 0
    · simp [e]
    have le : 1 ≤ p*i := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero e)
    have hd : ¬p ∣ p*i-1 := by
      intro hd
      exact nd ((Nat.dvd_sub_iff_right le (dvd_mul_right p i)).mp hd)
    have hu := h _ hd
    rw [Nat.cast_sub le,Nat.cast_one] at hu
    simpa using hu.neg
  · apply up_surjective
    have hd : ¬ p ∣ p*i+1 := by
      intro hd
      exact nd ((Nat.dvd_add_iff_right (dvd_mul_right p i)).mpr hd)
    simpa using h _ hd

lemma local_vanishing (h : LocalCoefficients p R) (hn : 1 < n % p) :
    Subsingleton (GroupAt R n k) := by
  have le : 1 ≤ n := by have := Nat.mod_le n p; omega
  have h₁ : ¬p ∣ n := by
    intro e
    rw [Nat.mod_eq_zero_of_dvd e] at hn
    omega
  have h₂ : ¬p ∣ n-1 := by
    intro e
    have eq : n % p = 1 % p := (Nat.modEq_iff_dvd' le).mpr e |>.symm
    exact hn.not_ge (eq.trans_le (Nat.mod_le 1 p))
  have hu := (h _ h₂).mul (h _ h₁)
  rw [Nat.cast_sub le,Nat.cast_one] at hu
  constructor
  intro x y
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  obtain ⟨b,hb⟩ := unit_boundary hu (annihilate f).symm
  obtain ⟨c,hc⟩ := unit_boundary hu (annihilate g).symm
  exact Quotient.sound (show (rel _ _ _).r f g from
    ⟨b-c,by rw [hb,hc]; exact (funext (d_sub b c)).symm⟩)


lemma modP {p : ℕ} (hp : p.Prime) : LocalCoefficients p (ZMod p) := by
  intro a ha
  exact (ZMod.isUnit_iff_coprime a p).mpr (hp.coprime_iff_not_dvd.mpr ha).symm

def denominators {p : ℕ} (hp : p.Prime) : Submonoid ℤ where
  carrier := {a | ¬p ∣ a.natAbs}
  one_mem' := hp.not_dvd_one
  mul_mem' := by
    intro a b ha hb h
    change p ∣ (a*b).natAbs at h
    rw [Int.natAbs_mul] at h
    exact (hp.dvd_mul.mp h).elim ha hb

abbrev LocalInt {p : ℕ} (hp : p.Prime) := Localization (denominators hp)

lemma localInt {p : ℕ} (hp : p.Prime) : LocalCoefficients p (LocalInt hp) := by
  intro a ha
  let x : denominators hp := ⟨a,ha⟩
  have h := IsLocalization.map_units (LocalInt hp) x
  change IsUnit (algebraMap ℤ (LocalInt hp) (a : ℤ)) at h
  simpa using h

end IndexGeometry.TOP05.JamesWeights.Columns

noncomputable section
namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec JointGeometry.Spectra.Specs
variable {n r : ℕ}

def fiber (z : Sites n) (a : ℝ) := Finset.univ.filter (fun i => (z.val i).1 = a)

def word (z : Sites n) : List ℕ := (coords z).sort.map (fun a => (fiber z a).card - 1)

lemma word_weight (z : Sites n) : wt (word z) = n := by
  have sum (l : List ℝ) (hl : l.Nodup) (h : ∀ a ∈ l, a ∈ coords z) :
      wt (l.map (fun a => (fiber z a).card - 1)) = ∑ a ∈ l.toFinset, (fiber z a).card := by
    induction l with
    | nil => simp [wt]
    | cons a l ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (h a (List.mem_cons_self ..))
      have he : 0 < (fiber z a).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hi⟩⟩
      rw [List.map_cons,wt,List.toFinset_cons,Finset.sum_insert (by simpa using hn),
        Nat.sub_add_cancel he,ih hd (fun b hb => h b (List.mem_cons_of_mem _ hb))]
  rw [word,sum _ (Finset.sort_nodup _ _) (by simp),Finset.sort_toFinset]
  simpa [coords,fiber] using (Finset.card_eq_sum_card_image (fun i => (z.val i).1)
    Finset.univ).symm

lemma word_perm (z : Sites n) (s : Equiv.Perm (Fin n)) :
    word ⟨z.val ∘ s,z.property.comp s.injective⟩ = word z := by
  let y : Sites n := ⟨z.val ∘ s,z.property.comp s.injective⟩
  have e : coords y = coords z := by
    ext a
    simp only [coords,Finset.mem_image,Finset.mem_univ,true_and,y,Function.comp_apply]
    constructor
    · rintro ⟨i,h⟩; exact ⟨s i,h⟩
    · rintro ⟨i,h⟩; exact ⟨s.symm i,by simpa using h⟩
  change word y = _
  rw [word,e,word]
  congr 1
  funext a
  have he : (fiber y a).map s.toEmbedding = fiber z a := by
    ext i
    simp [fiber,y]
  rw [← he,Finset.card_map]

open Classical in
def rawWord : Raw n (Spaces.sphere r) → Option (List ℕ)
  | .inl (z,x) => if ∃ i, x i = (Spaces.sphere r).point then none else some (word z)
  | .inr _ => none

lemma respects {u v : Raw n (Spaces.sphere r)} (e : Identify _ _ u v) :
    rawWord u = rawWord v := by
  cases e with
  | collapse z x i h => simp [rawWord,show ∃ j, x j = _ from ⟨i,h⟩]
  | perm z x s =>
    simp only [rawWord,word_perm,Function.comp_apply]
    have he : (∃ i, x i = (Spaces.sphere r).point) ↔ ∃ i, x (s i) = (Spaces.sphere r).point := s.surjective.exists
    split_ifs <;> first | rfl | tauto

/-- The column word of the underlying planar configuration. The collapsed
basepoint has no word, including in arity zero. -/
def stratum : power n r → Option (List ℕ) :=
  Quot.lift rawWord (fun _ _ => respects)

lemma none_iff (x : power n r) : stratum x = none ↔ x = (power n r).point := by
  constructor
  · induction x using Quot.ind with
    | _ u =>
      change rawWord u = none → _
      rcases u with ⟨z,v⟩|_
      · rw [rawWord]
        split
        · rename_i h
          obtain ⟨i,hi⟩ := h
          exact fun _ => Quot.sound (Identify.collapse z v i hi)
        · simp
      · exact fun _ => rfl
  · rintro rfl; rfl

open Topology Filter

lemma upper (z : Sites n) :
    ∀ᶠ y : Sites n in 𝓝 z, (coords z).card ≤ (coords y).card := by
  have ex (a : coords z) : ∃ i, (z.val i).1 = a.val := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp a.property
    exact ⟨i,h⟩
  choose rep hr using ex
  let f (y : Sites n) (a : coords z) := (y.val (rep a)).1
  have hc (a) : Continuous (fun y => f y a) :=
    ((continuous_apply (rep a)).comp continuous_subtype_val).fst
  have hd : ∀ᶠ y in 𝓝 z, ∀ a b, a ≠ b → f y a ≠ f y b := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases e : a = b
    · simp [e]
    have h : f z a ≠ f z b := by
      unfold f; rw [hr,hr]; exact fun he => e (Subtype.ext he)
    simpa [e] using (isOpen_ne_fun (hc a) (hc b)).eventually_mem h
  filter_upwards [hd] with y hy
  let g (a : coords z) : coords y :=
    ⟨f y a,Finset.mem_image.mpr ⟨rep a,Finset.mem_univ _,rfl⟩⟩
  have hi : Function.Injective g := fun a b e => by_contra fun he =>
    hy a b he (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective g hi

end IndexGeometry.TOP05.JamesWeights.Columns

noncomputable section
namespace IndexGeometry.TOP05.JamesWeights.Columns

variable {n i p : ℕ} {relat : Bool} {R : Type} [CommRing R]

@[simp] lemma extend_val (x : Grid R n relat i) (w : Index n relat i) :
    extend x w.val = x w := dite_eq_left w.property

lemma extend_support (x : Grid R n relat i) (w) (h : extend x w ≠ 0) :
    wt w = n ∧ w.length + i = n := by
  unfold extend at h
  split at h
  · rename_i e; exact ⟨e.1,e.2.1⟩
  · contradiction

lemma d_support (x : Grid R n relat i) (w) (h : d (extend x) w ≠ 0) :
    wt w = n ∧ w.length + i = n+1 := by
  by_contra he
  apply h
  rw [← d_zero]
  apply d_local
  intro t hw hl
  by_contra ht
  have := extend_support x t ht
  omega

def boundary (R : Type) [CommRing R] (n : ℕ) (relat : Bool) (i : ℕ) :
    Grid R n relat (i+1) →ₗ[R] Grid R n relat i where
  toFun x w := d (extend x) w.val
  map_add' x y := by
    have e : extend (x+y) = extend x - -extend y := by
      funext w; simp only [extend,Pi.sub_apply,Pi.neg_apply]; split <;> simp
    funext w
    change d (extend (x+y)) w.val = d (extend x) w.val + d (extend y) w.val
    rw [e,d_sub,d_neg,Pi.neg_apply,sub_neg_eq_add]
  map_smul' c x := by
    have e : extend (c • x) = c • extend x := by
      funext w; simp only [extend,Pi.smul_apply]; split <;> simp
    funext w
    change d (extend (c • x)) w.val = c * d (extend x) w.val
    rw [e,d_mul]

lemma ext_boundary (x : Grid R n relat (i+1)) (w : List ℕ)
    (h : relat = true → ∀ l, w ≠ 0 :: l) :
    extend (boundary R n relat i x) w = d (extend x) w := by
  unfold extend
  split
  · rfl
  · rename_i he
    symm
    by_contra hne
    obtain ⟨hw,hl⟩ := d_support x w hne
    exact he ⟨hw,by omega,h⟩

lemma d_congr (f g : Co R) (w : List ℕ) (h : ∀ l, w ≠ 0 :: l)
    (e : ∀ t, (∀ l, t ≠ 0 :: l) → f t = g t) : d f w = d g w := by
  rcases w with _|⟨_|a,w⟩
  · rfl
  · exact (h _ rfl).elim
  · have he : pre (a+1) f = pre (a+1) g := funext fun t => e _ (by simp)
    rw [d,d,he]
    cases w with
    | nil => rfl
    | cons b w =>
      simp only [merge]
      rw [e _ (by simp)]

theorem boundary_sq (x : Grid R n relat (i+1+1)) :
    boundary R n relat i (boundary R n relat (i+1) x) = 0 := by
  funext w
  change d (extend _) w.val = 0
  rw [← Pi.zero_apply (M := fun _ : List ℕ => R) w.val,← d_sq (extend x)]
  cases relat
  · exact congrArg (fun f => d f w.val) (funext fun u => ext_boundary _ u (by simp))
  · exact d_congr _ _ _ (w.property.2.2 rfl) fun t h => ext_boundary _ _ (fun _ => h)

def cycle (x : Grid R n relat i) : Prop :=
  ∀ w, (relat = true → ∀ l, w ≠ 0 :: l) → d (extend x) w = 0

lemma bottom_cycle (x : Grid R n relat 0) : cycle x := by
  intro w _
  by_contra h
  have := d_support x w h
  have := length_le w
  omega

lemma cycle_iff (x : Grid R n relat (i+1)) :
    cycle x ↔ boundary R n relat i x = 0 := by
  constructor
  · exact fun h => funext fun w => h _ w.property.2.2
  · intro e w h
    rw [← ext_boundary x w h,e]
    unfold extend; split <;> rfl

lemma boundary_of_extension (x : Grid R n relat i) (b : Co R)
    (e : ∀ w : Index n relat i, x w = d b w.val) :
    ∃ y, boundary R n relat i y = x := by
  refine ⟨fun t => b t.val,?_⟩
  funext w
  rw [e]
  change d (extend (n := n) (relat := relat) (i := i+1) (fun t => b t.val)) w.val = _
  let g : Co R := fun t => if wt t = n ∧ t.length + (i+1) = n then b t else 0
  have he : d g w.val = d b w.val := by
    apply d_local
    intro t ht hl
    have := w.property
    exact ite_eq_left (by omega)
  rw [← he]
  have eq (t : List ℕ) (h : relat = true → ∀ l, t ≠ 0 :: l) :
      extend (n := n) (relat := relat) (i := i+1) (fun v => b v.val) t = g t := by
    unfold extend g; split_ifs <;> first | rfl | tauto
  cases relat
  · rw [funext fun t => eq t (by simp)]
  · exact d_congr _ _ _ (w.property.2.2 rfl) fun t h => eq t (fun _ => h)

lemma full_exact (hc : LocalCoefficients p R) (hn : 1 < n % p)
    (x : Grid R n false i) (hx : cycle x) : ∃ y, boundary R n false i y = x := by
  let f : Coc R n ((n : ℤ)-i) := ⟨extend x, funext fun w => hx w (by simp),
    fun w h => by have := extend_support x w h; omega⟩
  let z : Coc R n ((n : ℤ)-i) := ⟨0,funext d_zero,by simp⟩
  have e := (local_vanishing (k := (n : ℤ)-i) hc hn).elim (Quotient.mk _ f) (Quotient.mk _ z)
  obtain ⟨b,hb⟩ := Quotient.exact e
  change extend x - 0 = d b at hb
  rw [sub_zero] at hb
  exact boundary_of_extension x b fun w => by rw [← hb,extend_val]

lemma relative_lift (hp : p.Prime) (hc : LocalCoefficients p R)
    (x : Grid R (p*n+1) true i) (hx : cycle x) :
    ∃ z : Coc R (p*n+1) ((p*n : ℕ)- (i : ℤ) + 1), ∀ w : Index (p*n+1) true i, z.val w.val = x w := by
  let k : ℤ := ((p*n : ℕ) : ℤ) - i
  let f := extend x
  let a := pre 0 (d f)
  have e : d f = left a := by
    funext w
    rcases w with _|⟨_|b,l⟩
    · rfl
    · rfl
    · exact hx _ (by simp)
  have da : d a = 0 := by
    funext l
    have h := congrFun (d_sq f) (0::l)
    rw [e,d_left,Pi.zero_apply,neg_eq_zero] at h
    exact h
  have ha (l) (hl : a l ≠ 0) : wt l = p*n ∧ (l.length : ℤ) = k+1 := by
    have h := d_support x (0::l) hl
    simp only [wt,List.length_cons] at h
    unfold k; omega
  let u : Coc R (p*n) (k+1) := ⟨a,da,ha⟩
  let z : Coc R (p*n) (k+1) := ⟨0,funext d_zero,by simp⟩
  have he : (rel R _ _).r (raise u) (raise z) := by
    refine ⟨f,?_⟩
    change left a - left (0 : Co R) = _
    rw [e]
    have hz : left (0 : Co R) = 0 := by
      funext w; rcases w with _|⟨_|b,l⟩ <;> rfl
    rw [hz,sub_zero]
  have eq : Quotient.mk (rel R _ _) u = Quotient.mk _ z :=
    (local_pairing hc hp n).1 (Quotient.sound he)
  obtain ⟨b,hb,sb⟩ := homogeneous_boundary u z (Quotient.exact eq)
  change a - 0 = d b at hb
  rw [sub_zero] at hb
  refine ⟨⟨f - -left b,?_,?_⟩,?_⟩
  · funext l
    rw [d_sub,d_neg,Pi.neg_apply,d_left,neg_neg,e,hb,sub_self,Pi.zero_apply]
  · intro w hw
    by_cases hf : f w = 0
    · have hn : left b w ≠ 0 := by
        intro h; apply hw; simp [hf,h]
      rcases w with _|⟨_|j,l⟩
      · exact (hn rfl).elim
      · have h := sb l hn
        simp only [wt,List.length_cons]
        unfold k at *
        omega
      · exact (hn rfl).elim
    · have := extend_support x w hf
      omega
  · intro w
    have hz : left b w.val = 0 := by
      have h := w.property.2.2 rfl
      rcases e : w.val with _|⟨_|j,l⟩
      · rfl
      · exact (h _ e).elim
      · rfl
    change (f - -left b) w.val = _
    simp [f,hz]

lemma relative_exact (hp : p.Prime) (hc : LocalCoefficients p R)
    (x : Grid R (p*n+1) true i) (hx : cycle x) :
    ∃ y, boundary R (p*n+1) true i y = x := by
  obtain ⟨z,hz⟩ := relative_lift hp hc x hx
  obtain ⟨q,hq⟩ := (local_pairing hc hp n).2 (Quotient.mk _ z)
  obtain ⟨u,rfl⟩ := Quotient.exists_rep q
  have eq : (rel _ _ _).r z (raise u) := Quotient.exact hq.symm
  obtain ⟨b,hb⟩ := eq
  apply boundary_of_extension x b
  intro w
  rw [← hb,Pi.sub_apply,hz]
  change x w = x w - left u.val w.val
  suffices left u.val w.val = 0 by rw [this,sub_zero]
  have h := w.property.2.2 rfl
  rcases e : w.val with _|⟨_|j,l⟩
  · rfl
  · exact (h _ e).elim
  · rfl

def Acyclic (R : Type) [CommRing R] (n : ℕ) (b : Bool) :=
  ∀ i (x : Grid R n b i), cycle x → ∃ y, boundary R n b i y = x

lemma split_cycles (h : Acyclic R n relat) (i : ℕ) :
    ∃ s : Grid R n relat i →ₗ[R] Grid R n relat (i+1),
      ∀ x, cycle x → boundary R n relat i (s x) = x := by
  induction i with
  | zero =>
    obtain ⟨s,hs⟩ := (boundary R n relat 0).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (fun x => h 0 x (bottom_cycle x)))
    exact ⟨s,fun x _ => DFunLike.congr_fun hs x⟩
  | succ i ih =>
    obtain ⟨s,hs⟩ := ih
    let B := boundary R n relat i
    let C := boundary R n relat (i+1)
    let P : Grid R n relat (i+1) →ₗ[R] Grid R n relat (i+1) :=
      LinearMap.id - s.comp B
    have pc (x) : P x ∈ LinearMap.range C := by
      apply h
      apply (cycle_iff _).mpr
      change B (x - s (B x)) = 0
      rw [map_sub,sub_eq_zero]
      apply Eq.symm
      apply hs
      cases i with
      | zero => exact bottom_cycle _
      | succ i => exact (cycle_iff _).mpr (boundary_sq x)
    obtain ⟨t,ht⟩ := Module.projective_lifting_property C.rangeRestrict
      (P.codRestrict (LinearMap.range C) pc) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    refine ⟨t,fun x hx => ?_⟩
    have e : C (t x) = x - s (B x) := congrArg Subtype.val (DFunLike.congr_fun ht x)
    have hz : B x = 0 := (cycle_iff x).mp hx
    rw [hz,map_zero,sub_zero] at e
    exact e

variable {M : Type*} [AddCommGroup M] [Module R M]

lemma dual_bottom (h : Acyclic R n relat) (u : Grid R n relat 0 →ₗ[R] M)
    (hu : ∀ x, u (boundary R n relat 0 x) = 0) : u = 0 := by
  ext x
  obtain ⟨y,rfl⟩ := h _ x (bottom_cycle x)
  exact hu y

lemma dual_exact (h : Acyclic R n relat) (u : Grid R n relat (i+1) →ₗ[R] M)
    (hu : ∀ x, u (boundary R n relat (i+1) x) = 0) :
    ∃ v : Grid R n relat i →ₗ[R] M, ∀ x, u x = v (boundary R n relat i x) := by
  obtain ⟨s,hs⟩ := split_cycles h i
  refine ⟨u.comp s,fun x => ?_⟩
  let B := boundary R n relat i
  have he : cycle (B x) := by
    cases i with
    | zero => exact bottom_cycle _
    | succ i => exact (cycle_iff _).mpr (boundary_sq x)
  have hc : cycle (x - s (B x)) := by
    rw [cycle_iff,map_sub,hs _ he]
    exact sub_self _
  obtain ⟨y,hy⟩ := h _ _ hc
  have hz := hu y
  rw [hy,map_sub,sub_eq_zero] at hz
  exact hz

end IndexGeometry.TOP05.JamesWeights.Columns

open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.JamesWeights
open JamesSplittingSpec TriangleSpec Columns
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable [a : Preadditive CatSp]

/-- A stable filtration with cofiber sequences Bᵢ → Fᵢ → Fᵢ₊₁ → ΣBᵢ.
Stages after the final step can be continued by identities. -/
structure Layers where
  T : CatSp ≌ CatSp
  F : ℕ → CatSp
  B : ℕ → CatSp
  attach : ∀ i, B i ⟶ F i
  incl : ∀ i, F i ⟶ F (i+1)
  proj : ∀ i, F (i+1) ⟶ T.functor.obj (B i)
  exact₁ : ∀ i, pair (attach i) (incl i)
  exact₂ : ∀ i, pair (incl i) (proj i)
  exact₃ : ∀ i, pair (proj i) (T.functor.map (attach i))

namespace Layers

variable (A : Layers) {Z : CatSp} {p i : ℕ}

def delta (i : ℕ) : A.B (i+1) ⟶ A.T.functor.obj (A.B i) :=
  A.attach (i+1) ≫ A.proj i

def first : ∀ i, A.F 0 ⟶ A.F i
  | 0 => 𝟙 _
  | i+1 => first i ≫ A.incl i

lemma comp_zero_pair {X Y W : CatSp} {f : X ⟶ Y} {g : Y ⟶ W}
    (h : pair f g) : f ≫ g = 0 :=
  (h W).1 g |>.mpr ⟨𝟙 _,Category.comp_id _⟩

/-- Exactness at the initial and subsequent terms of the cellular cochains. -/
def CellularExact (Z : CatSp) : Prop :=
  (∀ u : A.T.functor.obj (A.B 0) ⟶ Z, A.delta 0 ≫ u = 0 → u = 0) ∧
  ∀ i (u : A.T.functor.obj (A.B (i+1)) ⟶ Z), A.delta (i+1) ≫ u = 0 →
    ∃ v, u = A.T.functor.map (A.delta i) ≫ v

lemma obstruction (i : ℕ) (f : A.F i ⟶ Z) :
    A.delta i ≫ A.T.functor.map (A.attach i ≫ f) = 0 := by
  rw [delta,Functor.map_comp,Category.assoc,← Category.assoc (A.proj i),
    comp_zero_pair (A.exact₃ i),zero_comp,comp_zero]

lemma extend_start (he : A.CellularExact (A.T.functor.obj Z)) (f : A.F 0 ⟶ Z) :
    ∃ g : A.F 1 ⟶ Z, A.incl 0 ≫ g = f := by
  have := Telescope.additiveEquiv A.T
  have h : A.attach 0 ≫ f = 0 := by
    apply A.T.functor.map_injective
    rw [Functor.map_zero]
    exact he.1 _ (A.obstruction 0 f)
  exact ((A.exact₁ 0 Z).1 f).mp h

lemma extend_later (he : A.CellularExact (A.T.functor.obj Z)) (i : ℕ)
    (f : A.F (i+1) ⟶ Z) :
    ∃ g : A.F (i+2) ⟶ Z, A.first (i+2) ≫ g = A.first (i+1) ≫ f := by
  obtain ⟨v,hv⟩ := he.2 i _ (A.obstruction (i+1) f)
  obtain ⟨w,rfl⟩ := A.T.functor.map_surjective v
  rw [← Functor.map_comp] at hv
  have hw := A.T.functor.map_injective hv
  let f' := f - A.proj i ≫ w
  have h : A.attach (i+1) ≫ f' = 0 := by
    dsimp [f']
    rw [Preadditive.comp_sub,hw,delta,Category.assoc,sub_self]
  obtain ⟨g,hg⟩ := ((A.exact₁ (i+1) Z).1 f').mp h
  change A.incl (i+1) ≫ g = f' at hg
  refine ⟨g,?_⟩
  rw [first,Category.assoc,hg,first,Category.assoc,Category.assoc]
  dsimp [f']
  rw [Preadditive.comp_sub,← Category.assoc (A.incl i),comp_zero_pair (A.exact₂ i),
    zero_comp,sub_zero]

lemma onto (he : A.CellularExact (A.T.functor.obj Z)) (i : ℕ) :
    Function.Surjective (fun g : A.F i ⟶ Z => A.first i ≫ g) := by
  intro f
  induction i with
  | zero => exact ⟨f,Category.id_comp _⟩
  | succ i ih =>
    cases i with
    | zero =>
      obtain ⟨g,hg⟩ := A.extend_start he f
      exact ⟨g,by dsimp only; rw [first,first,Category.id_comp,hg]⟩
    | succ i =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨k,hk⟩ := A.extend_later he i g
      exact ⟨k,hk.trans hg⟩

lemma null_step (he : A.CellularExact Z) (i : ℕ) (f : A.F (i+2) ⟶ Z)
    (hz : A.incl i ≫ A.incl (i+1) ≫ f = 0) :
    A.incl (i+1) ≫ f = 0 := by
  obtain ⟨u,hu⟩ := ((A.exact₂ i Z).1 _).mp hz
  change A.proj i ≫ u = A.incl (i+1) ≫ f at hu
  have h : A.delta i ≫ u = 0 := by
    rw [delta,Category.assoc,hu,← Category.assoc,comp_zero_pair (A.exact₁ _),zero_comp]
  rw [← hu]
  cases i with
  | zero => rw [he.1 _ h,comp_zero]
  | succ i =>
    obtain ⟨v,hv⟩ := he.2 i u h
    rw [hv,delta,Functor.map_comp,Category.assoc,← Category.assoc (A.proj (i+1)),
      comp_zero_pair (A.exact₃ _),zero_comp]

lemma restrict_zero (he : A.CellularExact Z) (i : ℕ) (f : A.F (i+1) ⟶ Z)
    (hz : A.first (i+1) ≫ f = 0) : A.incl i ≫ f = 0 := by
  induction i with
  | zero => simpa only [first,Category.id_comp] using hz
  | succ i ih =>
    rw [first,Category.assoc] at hz
    exact A.null_step he i f (ih _ hz)

theorem bijective (he : A.CellularExact Z) (hs : A.CellularExact (A.T.functor.obj Z))
    (i : ℕ) [IsIso (A.incl i)] :
    Function.Bijective (fun f : A.F i ⟶ Z => A.first i ≫ f) := by
  refine ⟨?_,A.onto hs i⟩
  intro f g h
  let k := inv (A.incl i) ≫ (f-g)
  have hk : A.incl i ≫ k = f-g := IsIso.hom_inv_id_assoc _ _
  have hz : A.first (i+1) ≫ k = 0 := by
    rw [first,Category.assoc,hk,Preadditive.comp_sub,sub_eq_zero]
    exact h
  exact sub_eq_zero.mp (hk.symm.trans (A.restrict_zero he i k hz))

end Layers

lemma localModule {Z : CatSp} {p : ℕ} (hp : p.Prime) (hz : Local p Z) (S : CatSp) :
    Nonempty (Module (LocalInt hp) (S ⟶ Z)) := by
  let M := S ⟶ Z
  have hx (d : denominators hp) :
      IsUnit (algebraMap ℤ (Module.End ℤ M) d.val) := by
    have h : Function.Bijective (fun f : S ⟶ Z => d.val.natAbs • f) := by
      have := hz d.val.natAbs d.property
      have e : (fun f : S ⟶ Z => d.val.natAbs • f) =
          (fun f : S ⟶ Z => f ≫ (d.val.natAbs • 𝟙 Z)) := by
        funext f; rw [Preadditive.comp_nsmul,Category.comp_id]
      rw [e]
      exact ⟨fun _ _ eq => (cancel_mono _).mp eq,
        fun f => ⟨f ≫ inv (d.val.natAbs • 𝟙 Z),by dsimp only; rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩⟩
    have u : IsUnit (algebraMap ℤ (Module.End ℤ M) (d.val.natAbs : ℤ)) := by
      let b := algebraMap ℤ (Module.End ℤ M) (d.val.natAbs : ℤ)
      have hb : Function.Bijective b := by
        change Function.Bijective (fun x : S ⟶ Z => (d.val.natAbs : ℤ) • x)
        simpa only [natCast_zsmul] using h
      let c := LinearEquiv.ofBijective b hb
      exact ⟨⟨b,c.symm.toLinearMap,LinearMap.ext (fun x => c.apply_symm_apply x),
        LinearMap.ext (fun x => c.symm_apply_apply x)⟩,rfl⟩
    rcases Int.natAbs_eq d.val with e|e
    · exact e.symm ▸ u
    · rw [e,map_neg]; exact u.neg
  have : IsLocalizedModule (denominators hp) (LinearMap.id : M →ₗ[ℤ] M) :=
    ⟨hx,fun y => ⟨(y,1),one_smul _ _⟩,fun {x y} h => ⟨1,congrArg (fun z : M => (1 : denominators hp) • z) h⟩⟩
  exact ⟨IsLocalizedModule.module (denominators hp) (LinearMap.id : M →ₗ[ℤ] M)⟩

namespace Layers

open Classical
attribute [local instance] Fintype.ofFinite

variable {R : Type} [CommRing R] {i n : ℕ} {b : Bool}

omit a in
lemma cast_d (R : Type) [CommRing R] (f : Co ℤ) (w) :
    d (fun t => (f t : R)) w = ((d f w : ℤ) : R) := by
  induction w generalizing f with
  | nil => simp [d]
  | cons a w ih =>
    rw [d,d,Int.cast_sub]
    change _ - d (fun t => ((pre a f t : ℤ) : R)) w = _
    rw [ih]
    cases w <;> simp [merge,bin]

omit a in
lemma boundary_unit (x : Index n b (i+1)) (y : Index n b i) :
    Columns.boundary R n b i (fun t => if x = t then 1 else 0) y =
      (coefficient x y : R) := by
  let u : Grid ℤ n b (i+1) := fun t => if x = t then 1 else 0
  have e : Columns.extend (n := n) (relat := b) (i := i+1)
      (fun t => if x = t then (1 : R) else 0) = (fun t => ((Columns.extend u t : ℤ) : R)) := by
    funext t; simp only [Columns.extend,u]; split_ifs <;> simp
  change d (Columns.extend _) y.val = ((d (Columns.extend u) y.val : ℤ) : R)
  rw [e,cast_d]

/-- Coordinates on a stable layer, in terms of maps from a common object. -/
structure Frame (S X : CatSp) (n : ℕ) (b : Bool) (i : ℕ) where
  gen : Index n b i → (S ⟶ X)
  colim : IsColimit (Cofan.mk X gen)

variable {S X Y Z : CatSp}

def Matrix (u : Frame S X n b (i+1)) (v : Frame S Y n b i) (f : X ⟶ Y) : Prop :=
  ∀ x, u.gen x ≫ f = ∑ y, coefficient x y • v.gen y

namespace Frame

omit a in
lemma ext (v : Frame S X n b i) {f g : X ⟶ Z}
    (h : ∀ x, v.gen x ≫ f = v.gen x ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext v.colim _ _ h

variable (R) [Module R (S ⟶ Z)]

def read (v : Frame S X n b i) (f : X ⟶ Z) : Grid R n b i →ₗ[R] (S ⟶ Z) where
  toFun x := ∑ j, x j • (v.gen j ≫ f)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

lemma read_unit (v : Frame S X n b i) (f : X ⟶ Z) (x : Index n b i) :
    v.read R f (fun t => if x = t then 1 else 0) = v.gen x ≫ f := by
  change (∑ j, (if x = j then (1 : R) else 0) • (v.gen j ≫ f)) = _
  simp [ite_smul]

lemma incidence (u : Frame S X n b (i+1)) (v : Frame S Y n b i) (f : X ⟶ Y)
    (h : Matrix u v f) (g : Y ⟶ Z) (x : Index n b (i+1)) :
    u.gen x ≫ f ≫ g =
      v.read R g (Columns.boundary R n b i (fun t => if x = t then 1 else 0)) := by
  rw [← Category.assoc,h,Preadditive.sum_comp]
  change _ = ∑ j, (Columns.boundary R n b i (fun t => if x = t then 1 else 0)) j • (v.gen j ≫ g)
  simp only [boundary_unit,Int.cast_smul_eq_zsmul,Preadditive.zsmul_comp]

lemma cocycle (u : Frame S X n b (i+1)) (v : Frame S Y n b i) {f : X ⟶ Y}
    (h : Matrix u v f) {g : Y ⟶ Z} (hg : f ≫ g = 0) (x : Grid R n b (i+1)) :
    v.read R g (Columns.boundary R n b i x) = 0 := by
  rw [pi_eq_sum_univ x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,map_smul,← incidence R u v f h,hg,comp_zero,smul_zero]

lemma onto (u : Frame S X n b i) (l : Grid R n b i →ₗ[R] (S ⟶ Z)) :
    ∃ f : X ⟶ Z, u.read R f = l := by
  let r (x : Index n b i) := l (fun t => if x = t then 1 else 0)
  let f := Cofan.IsColimit.desc u.colim r
  have hf (x) : u.gen x ≫ f = r x := Cofan.IsColimit.fac u.colim r x
  refine ⟨f,LinearMap.ext fun x => ?_⟩
  rw [pi_eq_sum_univ x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,read_unit,hf]
end Frame

variable (A : Layers) {p : ℕ}

/-- Only adjacent incidence matrices are required. All maps in a row are
expressed in the same suspended coordinates, also at the ends. -/
def HasMatrices (n : ℕ) (b : Bool) : Prop :=
  (∃ (S : CatSp) (u : Frame S (A.B 1) n b 1)
    (v : Frame S (A.T.functor.obj (A.B 0)) n b 0), Matrix u v (A.delta 0)) ∧
  ∀ i : ℕ, ∃ (S : CatSp) (u : Frame S (A.B (i+2)) n b (i+2))
    (v : Frame S (A.T.functor.obj (A.B (i+1))) n b (i+1))
    (w : Frame S (A.T.functor.obj (A.T.functor.obj (A.B i))) n b i),
      Matrix u v (A.delta (i+1)) ∧ Matrix v w (A.T.functor.map (A.delta i))

theorem exact_of_matrices (hp : p.Prime) (h : A.HasMatrices n b)
    (hc : Acyclic (LocalInt hp) n b) (hz : Local p Z) : A.CellularExact Z := by
  constructor
  · intro f hf
    obtain ⟨S,u,v,hm⟩ := h.1
    obtain ⟨modS⟩ := localModule hp hz S
    have he := dual_bottom hc (v.read (LocalInt hp) f) (Frame.cocycle _ u v hm hf)
    apply v.ext
    intro x
    rw [← Frame.read_unit (LocalInt hp),he,comp_zero,LinearMap.zero_apply]
  · intro i f hf
    obtain ⟨S,u,v,w,hu,hv⟩ := h.2 i
    obtain ⟨modS⟩ := localModule hp hz S
    obtain ⟨g,hg⟩ := dual_exact hc (v.read (LocalInt hp) f) (Frame.cocycle _ u v hu hf)
    obtain ⟨k,hk⟩ := Frame.onto _ w g
    refine ⟨k,v.ext (fun x => ?_)⟩
    rw [← Frame.read_unit (LocalInt hp) v f x,hg,← hk,Frame.incidence (LocalInt hp) v w _ hv]

theorem inverts (hp : p.Prime) (h : A.HasMatrices n b) (hc : Acyclic (LocalInt hp) n b)
    (i : ℕ) [IsIso (A.incl i)] : Inverts p (A.first i) := by
  intro Z hz
  exact A.bijective (A.exact_of_matrices hp h hc hz)
    (A.exact_of_matrices hp h hc (local_inverse hz A.T.symm)) i

omit a in
def Frame.shift (T : CatSp ≌ CatSp) (u : Frame S X n b i) :
    Frame (T.functor.obj S) (T.functor.obj X) n b i :=
  ⟨fun j => T.functor.map (u.gen j),
    isColimitCofanMkObjOfIsColimit T.functor _ _ u.colim⟩

lemma Matrix.shift (T : CatSp ≌ CatSp) {u : Frame S X n b (i+1)} {v : Frame S Y n b i}
    {f : X ⟶ Y} (h : Matrix u v f) :
    Matrix (u.shift T) (v.shift T) (T.functor.map f) := by
  have := Telescope.additiveEquiv T
  intro x
  simp only [Frame.shift,← Functor.map_comp,h x,Functor.map_sum,Functor.map_zsmul]

/-- Sufficient geometric data. In codimension i the generators for the
attaching object have undergone i suspensions. -/
def Incidences (n : ℕ) (b : Bool) : Prop :=
  ∃ (S : CatSp) (u : ∀ i, Frame (iter A.T S i) (A.B i) n b i),
  ∀ i, Matrix (u (i+1)) ((u i).shift A.T) (A.delta i)

theorem hasMatrices (h : A.Incidences n b) : A.HasMatrices n b := by
  obtain ⟨S,u,hu⟩ := h
  exact ⟨⟨_,u 1,(u 0).shift A.T,hu 0⟩,
    fun i => ⟨_,u (i+2),(u (i+1)).shift A.T,((u i).shift A.T).shift A.T,
      hu (i+1),(hu i).shift A.T⟩⟩

def EndsAt (X : CatSp) : Prop := ∃ i, IsIso (A.incl i) ∧ Nonempty (A.F i ≅ X)

lemma compare (hp : p.Prime) (h : A.Incidences n b) (hc : Acyclic (LocalInt hp) n b)
    (endX : A.EndsAt X) (e : Y ≅ A.F 0) : ∃ f : Y ⟶ X, Inverts p f := by
  obtain ⟨i,hi,⟨t⟩⟩ := endX
  refine ⟨e.hom ≫ A.first i ≫ t.hom,fun Z hz => ?_⟩
  have hh := A.inverts hp (A.hasMatrices h) hc i Z hz
  constructor
  · intro g k he
    simp only [Category.assoc] at he
    exact (cancel_epi t.hom).mp (hh.1 ((cancel_epi e.hom).mp he))
  · intro g
    obtain ⟨k,hk⟩ := hh.2 (e.inv ≫ g)
    change A.first i ≫ k = _ at hk
    exact ⟨t.inv ≫ k,by simp only [Category.assoc,Iso.hom_inv_id_assoc,hk]⟩

end Layers

end IndexGeometry.TOP05.JamesWeights

namespace IndexGeometry.TOP05.JamesWeights
open JamesSplittingSpec TriangleSpec JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable [a : Preadditive CatSp]

namespace Strict

variable {A B C : CatSp} {f : A ⟶ B} {g : B ⟶ C}

lemma pair_map (T : CatSp ≌ CatSp) (h : pair f g) :
    pair (T.functor.map f) (T.functor.map g) := by
  have := Telescope.additiveEquiv T
  have hz : T.functor.map f ≫ T.functor.map g = 0 := by
    rw [← Functor.map_comp, Layers.comp_zero_pair h,Functor.map_zero]
  intro Z
  let e := T.counitIso.app Z
  constructor
  · intro x
    constructor
    · intro hx
      change T.functor.map f ≫ x = 0 at hx
      obtain ⟨v,hv⟩ := T.functor.map_surjective (x ≫ e.inv)
      have he : f ≫ v = 0 := by
        apply T.functor.map_injective
        rw [Functor.map_comp,hv,← Category.assoc,hx,zero_comp,Functor.map_zero]
      obtain ⟨w,hw⟩ := ((h _).1 v).mp he
      change g ≫ w = v at hw
      refine ⟨T.functor.map w ≫ e.hom,?_⟩
      change T.functor.map g ≫ _ = _
      rw [← Category.assoc,← Functor.map_comp,hw,hv,Category.assoc,e.inv_hom_id]; exact Category.comp_id x
    · rintro ⟨x,rfl⟩
      change T.functor.map f ≫ T.functor.map g ≫ x = 0
      rw [← Category.assoc,hz,zero_comp]
  · intro x
    constructor
    · intro hx
      change x ≫ T.functor.map g = 0 at hx
      obtain ⟨v,hv⟩ := T.functor.map_surjective (e.hom ≫ x)
      have he : v ≫ g = 0 := by
        apply T.functor.map_injective
        rw [Functor.map_comp,hv,Category.assoc,hx,comp_zero,Functor.map_zero]
      obtain ⟨w,hw⟩ := ((h _).2 v).mp he
      change w ≫ f = v at hw
      refine ⟨e.inv ≫ T.functor.map w,?_⟩
      change (e.inv ≫ _) ≫ T.functor.map f = _
      rw [Category.assoc,← Functor.map_comp,hw,hv,e.inv_hom_id_assoc]
    · rintro ⟨x,rfl⟩
      change (x ≫ T.functor.map f) ≫ T.functor.map g = 0
      rw [Category.assoc,hz,comp_zero]

lemma pair_rotate {B' C' : CatSp} (e : B ≅ B') (t : C ≅ C')
    (g' : B' ⟶ C') (eq : g ≫ t.hom = e.hom ≫ g') (h : pair f g) :
    pair (f ≫ e.hom) g' := by
  have hz : (f ≫ e.hom) ≫ g' = 0 := by
    rw [Category.assoc,← eq,← Category.assoc,Layers.comp_zero_pair h,zero_comp]
  intro Z
  constructor
  · intro x
    constructor
    · intro hx
      change (f ≫ e.hom) ≫ x = 0 at hx
      rw [Category.assoc] at hx
      obtain ⟨y,hy⟩ := ((h Z).1 _).mp hx
      change g ≫ y = e.hom ≫ x at hy
      refine ⟨t.inv ≫ y,?_⟩
      change g' ≫ t.inv ≫ y = x
      apply (cancel_epi e.hom).mp
      rw [← Category.assoc,← eq,Category.assoc,t.hom_inv_id_assoc,hy]
    · rintro ⟨x,rfl⟩
      change (f ≫ e.hom) ≫ g' ≫ x = 0
      rw [← Category.assoc,hz,zero_comp]
  · intro x
    constructor
    · intro hx
      change x ≫ g' = 0 at hx
      have he : (x ≫ e.inv) ≫ g = 0 := by
        apply (cancel_mono t.hom).mp
        rw [zero_comp,Category.assoc,eq,Category.assoc,e.inv_hom_id_assoc,hx]
      obtain ⟨y,hy⟩ := ((h Z).2 _).mp he
      change y ≫ f = x ≫ e.inv at hy
      refine ⟨y,?_⟩
      change y ≫ f ≫ e.hom = x
      rw [← Category.assoc,hy,Category.assoc,e.inv_hom_id,Category.comp_id]
    · rintro ⟨x,rfl⟩
      change (x ≫ f ≫ e.hom) ≫ g' = 0
      rw [Category.assoc,hz,comp_zero]

lemma pair_post {C' : CatSp} (t : C ≅ C') (h : pair f g) : pair f (g ≫ t.hom) := by
  simpa only [Iso.refl_hom,Category.comp_id] using
    (pair_rotate (Iso.refl _) t (g ≫ t.hom) (by simp) h)

abbrev T : CatSp ≌ CatSp := Triangles.suspensionEquivalence.{0}.choose
abbrev α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor :=
  Triangles.suspensionEquivalence.{0}.choose_spec.1.some

variable {X : ℕ → Spc} (u : ∀ i, X i ⟶ X (i+1))

/-- Suspending the entire filtration makes the actual cones the attaching
objects. The projection of one cone boundary onto the preceding suspended cone
is the cellular incidence morphism. -/
def layers : Layers where
  T := T
  F i := T.functor.obj (L.obj (X i))
  B i := L.obj (convenientMappingCofiber (u i))
  attach i := L.map (convenientBoundary (u i)) ≫ α.hom.app _
  incl i := T.functor.map (L.map (u i))
  proj i := T.functor.map (L.map (convenientCofiberInclusion (u i)))
  exact₁ i := pair_rotate (α.app _) (α.app _) _ (α.hom.naturality (u i))
    (Triangles.exactness a (u i)).2.2
  exact₂ i := pair_map T (Triangles.exactness a (u i)).1
  exact₃ i := pair_map T (pair_post (α.app _) (Triangles.exactness a (u i)).2.1)

end Strict
end IndexGeometry.TOP05.JamesWeights

namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec JamesWeightsSpec JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec Topology Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n r i : ℕ} {b : Bool}

lemma leader_open (n : ℕ) : IsOpen {z : Sites n | Leader z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨j,hj⟩
  have c (k) : Continuous (fun z : Sites n => (z.val k).1) :=
    ((continuous_apply k).comp continuous_subtype_val).fst
  have h : ∀ᶠ y in 𝓝 z, ∀ k, k ≠ j → (y.val j).1 < (y.val k).1 := by
    apply eventually_all.mpr
    intro k
    by_cases he : k = j
    · simp [he]
    exact ((isOpen_lt (c j) (c k)).eventually_mem (hj k he)).mono fun _ h _ => h
  exact h.mono fun _ hy => ⟨j,hy⟩

lemma allowed_open (b : Bool) (n i : ℕ) : IsOpen {z : Sites n | allowed b i z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z (h|⟨e,h⟩)
  · exact (upper z).mono fun y hy => Or.inl (by omega)
  · exact ((leader_open n).eventually_mem h).mono fun y hy => Or.inr ⟨e,hy⟩

def into (n r : ℕ) (b : Bool) (i : ℕ) : BasedMap (Stage n r b i) (power n r) :=
  ⟨⟨Quot.lift image (fun _ _ h => h),continuous_quot_lift _
    (continuous_quot_mk.comp continuous_subtype_val)⟩,rfl⟩

lemma into_inj : Function.Injective (into n r b i) := by
  intro x y
  obtain ⟨u,rfl⟩ := (quotient_q n r b i).surjective x
  obtain ⟨v,rfl⟩ := (quotient_q n r b i).surjective y
  exact fun h => Quot.sound h

lemma stageCG (h : IsCGWH (power n r)) (b : Bool) (i : ℕ) :
    IsCGWH (Stage n r b i) := by
  let : MetricSpace (Spaces.sphere r) := inferInstanceAs (MetricSpace (P202.Cellular.Sphere (r+1)))
  let : MetricSpace (Raw n (Spaces.sphere r)) := Metric.metricSpaceSum
  refine ⟨uCompactlyGeneratedSpace_of_coinduced (quotient_q n r b i).continuous rfl,?_⟩
  intro K f g
  have hc := h.2 K ((into n r b i).hom.comp f) ((into n r b i).hom.comp g)
  convert hc using 1
  ext t
  exact (into_inj (n := n) (r := r) (b := b) (i := i)).eq_iff.symm

lemma into_step (x : Stage n r b i) :
    into n r b (i+1) (step n r b i x) = into n r b i x := by
  obtain ⟨u,rfl⟩ := (quotient_q n r b i).surjective x
  rfl

lemma full_raw (h : n < i) (u : Raw n (Spaces.sphere r)) : allowedRaw b i u := by
  rcases u with ⟨z,x⟩|_
  · exact Or.inl (by omega)
  · trivial

lemma into_invertible (h : n < i) : Triangles.invertible (into n r b i) := by
  let f : Raw n (Spaces.sphere r) → Stage n r b i := fun u => q ⟨u,full_raw h u⟩
  have he : ∀ u v, Identify _ _ u v → f u = f v :=
    fun _ _ e => Quot.sound (Quot.sound e)
  let g : BasedMap (power n r) (Stage n r b i) :=
    ⟨⟨Quot.lift f he,continuous_quot_lift he
      ((quotient_q _ _ _ _).continuous.comp (continuous_id.subtype_mk _))⟩,rfl⟩
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := (quotient_q n r b i).surjective x
    rfl
  · intro y
    obtain ⟨u,rfl⟩ := Quot.exists_rep y
    rfl

lemma step_invertible (h : n < i) : Triangles.invertible (step n r b i) := by
  obtain ⟨g,hl,hr⟩ := into_invertible (b := b) (r := r) h
  refine ⟨g.comp (into n r b (i+1)),?_,?_⟩
  · intro x
    change g (into _ _ _ _ (step _ _ _ _ x)) = _
    rw [into_step]
    exact hl x
  · intro x
    apply into_inj (n := n) (r := r) (b := b) (i := i+1)
    change into _ _ _ _ (step _ _ _ _ (g (into _ _ _ _ x))) = _
    rw [into_step]
    exact hr _

lemma empty_stage (n r : ℕ) : Subsingleton (Stage n r false 0) := by
  have e (x : Stage n r false 0) : x = (Stage n r false 0).point := by
    obtain ⟨⟨u,hu⟩,rfl⟩ := (quotient_q n r false 0).surjective x
    rcases u with ⟨z,v⟩|_
    · have h : (coords z).card ≤ n := by
        simpa [coords] using (Finset.card_image_le (s := Finset.univ) (f := fun i => (z.val i).1))
      rcases hu with h'|⟨h',_⟩
      · omega
      · contradiction
    · rfl
  exact ⟨fun x y => (e x).trans (e y).symm⟩

open JointGeometry.StableExact.Biproducts IndexGeometry.TOP05.Sequential

lemma free_invertible {X Y : Spaces.Objects.{0}} {f : BasedMap X.val Y.val}
    (hf : Triangles.invertible f) : IsIso (freeMap (X := X) (Y := Y) f) := by
  obtain ⟨g,l,r⟩ := hf
  refine ⟨freeMap (X := Y) (Y := X) g,?_,?_⟩
  · apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := X.val)
    exact l
  · apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := Y.val)
    exact r

variable [a : Preadditive CatSp]

lemma point_zero (n r) (h : IsCGWH (Stage n r false 0)) : IsZero (spectrum _ h) := by
  let X := suspensionSpectrumOf (⟨Stage n r false 0,h⟩ : Spaces.Objects.{0})
  have he : 𝟙 X = constantConvenientMap X X := by
    apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := Stage n r false 0)
    intro x
    exact (empty_stage n r).elim _ _
  apply IsZero.of_epi_eq_zero (𝟙 (L.obj X))
  rw [← L.map_id,he]
  exact localizationMap_constant _ _

abbrev obj (h : IsCGWH (power n r)) (b : Bool) (i : ℕ) : Spaces.Objects.{0} :=
  ⟨Stage n r b i,stageCG h b i⟩

def stepSp (h : IsCGWH (power n r)) (b : Bool) (i : ℕ) :
    suspensionSpectrumOf (obj h b i) ⟶ suspensionSpectrumOf (obj h b (i+1)) :=
  u (stageCG h b) i

def tower (h : IsCGWH (power n r)) (b : Bool) : Layers :=
  Strict.layers (X := fun i => suspensionSpectrumOf (obj h b i)) (stepSp h b)

lemma tower_end (h : IsCGWH (power n r)) (b : Bool) :
    (tower h b).EndsAt (Strict.T.functor.obj (spectrum _ h)) := by
  have hs : IsIso (stepSp h b (n+1)) :=
    free_invertible (X := obj h b _) (Y := obj h b _) (step_invertible (Nat.lt_succ_self n))
  let f := freeMap (X := obj h b (n+1)) (Y := ⟨_,h⟩) (into n r b (n+1))
  have hf : IsIso f := free_invertible (X := obj h b _) (Y := ⟨_,h⟩)
    (into_invertible (Nat.lt_succ_self n))
  refine ⟨n+1,?_,⟨Strict.T.functor.mapIso (L.mapIso (asIso f))⟩⟩
  change IsIso (Strict.T.functor.map (L.map (stepSp h b (n+1))))
  infer_instance

lemma reflect_inverts {p : ℕ} (T : CatSp ≌ CatSp) {X Y : CatSp} (f : X ⟶ Y)
    (h : Inverts p (T.functor.map f)) : Inverts p f := by
  intro Z hz
  have e := h (T.functor.obj Z) (local_inverse hz T.symm)
  constructor
  · intro g k he
    apply T.functor.map_injective
    apply e.1
    simpa only [Functor.map_comp] using congrArg T.functor.map
      (show f ≫ g = f ≫ k from he)
  · intro g
    obtain ⟨k,hk⟩ := e.2 (T.functor.map g)
    obtain ⟨u,rfl⟩ := T.functor.map_surjective k
    exact ⟨u,T.functor.map_injective ((T.functor.map_comp f u).trans hk)⟩

def Geometry (r : ℕ) (h : ∀ n, IsCGWH (power n r)) : Prop :=
  (∀ n, 1 < n → (tower (h n) false).Incidences n false) ∧
  ∀ n, (tower (h (n+1)) true).Incidences (n+1) true ∧
    Nonempty (susp r (P r n (h n)) ≅ spectrum _ (stageCG (h (n+1)) true 0))

lemma comparison {p : ℕ} (hp : p.Prime) {h : ∀ n, IsCGWH (power n r)}
    (geom : Geometry r h) : Comparison p r h := by
  constructor
  · intro n hn Z hz
    let A := tower (h n) false
    obtain ⟨f,hf⟩ := A.compare hp (geom.1 n (hn.trans_le (Nat.mod_le n p)))
      (fun _ => full_exact (localInt hp) hn) (tower_end _ _) (Iso.refl _)
    have zero : IsZero (A.F 0) :=
      Functor.map_isZero Strict.T.functor (point_zero _ _ (stageCG (h n) false 0))
    refine ⟨fun g k => Strict.T.functor.map_injective ?_⟩
    apply (hf _ (local_inverse hz Strict.T.symm)).1
    exact zero.eq_of_src _ _
  · intro i
    obtain ⟨inc,⟨e⟩⟩ := geom.2 (p*i)
    obtain ⟨f,hf⟩ := (tower (h (p*i+1)) true).compare hp inc
      (fun _ => relative_exact hp (localInt hp)) (tower_end _ _) (Strict.T.functor.mapIso e)
    obtain ⟨g,rfl⟩ := Strict.T.functor.map_surjective f
    exact ⟨g,reflect_inverts _ _ hf⟩

omit a in
theorem openStageReduction
    (geom : ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m → ∀ h, Geometry (2*m-1) h) :
    JamesWeightsSpec.result :=
  assemble (by intro inst p m hp hm h; exact comparison hp (geom m hm h))

end IndexGeometry.TOP05.JamesWeights.Columns

namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec
variable {n : ℕ}

lemma leader_iff (z : Sites n) : Leader z ↔ ∃ l, word z = 0 :: l := by
  have mem (j : Fin n) : (z.val j).1 ∈ (coords z).sort :=
    (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  cases e : (coords z).sort with
  | nil =>
    constructor
    · rintro ⟨j,_⟩
      simpa [e] using mem j
    · simp [word,e]
  | cons a l =>
    have h : a ∈ coords z := (Finset.mem_sort (· ≤ ·)).mp (by rw [e]; simp)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    have least (k : Fin n) : a ≤ (z.val k).1 := by
      have p := (coords z).pairwise_sort (· ≤ ·)
      have m := mem k
      rw [e,List.pairwise_cons] at p
      rw [e,List.mem_cons] at m
      exact m.elim (fun he => he.ge) (p.1 _)
    have hmem (k : Fin n) : k ∈ fiber z a ↔ (z.val k).1 = a := by simp [fiber]
    have hcard : 0 < (fiber z a).card := Finset.card_pos.mpr ⟨j,(hmem j).mpr hj⟩
    simp only [word,e,List.map_cons,List.cons.injEq]
    constructor
    · rintro ⟨u,hu⟩
      have eq : u = j := by
        by_contra ne
        exact (least u).not_gt ((hu j (Ne.symm ne)).trans_eq hj)
      subst u
      have hs : fiber z a = {j} := by
        ext k
        rw [hmem,Finset.mem_singleton]
        exact ⟨fun he => Classical.byContradiction fun ne => (hu k ne).ne (hj.trans he.symm),
          fun he => he ▸ hj⟩
      simp [hs]
    · intro he
      have hc : (fiber z a).card = 1 := by omega
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
      refine ⟨j,fun k ne => ?_⟩
      rw [hj]
      apply lt_of_le_of_ne (least k)
      intro eq
      have hk := (hmem k).mpr eq.symm
      have hj' := (hmem j).mpr hj
      rw [hu,Finset.mem_singleton] at hk hj'
      exact ne (hk.trans hj'.symm)

lemma added_iff (z : Sites n) (b : Bool) (i : ℕ) :
    allowed b (i+1) z ∧ ¬ allowed b i z ↔
      ∃ w : Index n b i, w.val = word z := by
  have length : (word z).length = (coords z).card := by simp [word]
  simp only [allowed,leader_iff]
  constructor
  · rintro ⟨h,h'⟩
    have he : ¬ (b = true ∧ ∃ l, word z = 0 :: l) := fun a => h' (.inr a)
    have h₁ := h.resolve_right he
    have h₂ : ¬ n < (coords z).card + i := fun a => h' (.inl a)
    exact ⟨⟨word z,word_weight z,by omega,fun hb l e => he ⟨hb,l,e⟩⟩,rfl⟩
  · rintro ⟨⟨w,_,hw,hr⟩,e⟩
    change w = word z at e
    subst w
    exact ⟨.inl (by omega),fun h => h.elim (fun _ => by omega)
      (fun ⟨hb,l,hl⟩ => hr hb l hl)⟩

end IndexGeometry.TOP05.JamesWeights.Columns

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesWeights.Columns.Sector
open Insertion JamesSplittingSpec JamesWeightsSpec TriangleSpec Topology Filter
open scoped unitInterval
open P202Specs.Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n r : ℕ}

abbrev S (r : ℕ) := Spaces.sphere r
abbrev V (n r : ℕ) := Stage (n+1) r true 0
abbrev D (n r : ℕ) := ((ℝ × ℝ) × S r) × power n r

def shift (a : ℝ × ℝ) (z : Sites n) : Sites n :=
  ⟨fun i => a + z.val i, fun _ _ h => z.property (add_left_cancel h)⟩

lemma headed (a : ℝ × ℝ) (z : Sites n) :
    ∀ k, k ≠ 0 → ((shift a (sites z)).val 0).1 < ((shift a (sites z)).val k).1 := by
  intro k
  cases k using Fin.cases
  · simp
  · simp [shift,sites,right,Real.exp_pos]

def place (a : ℝ × ℝ) (u : S r) : Raw n (S r) → V n r
  | .inl (z,x) => q ⟨.inl (shift a (sites z),Fin.cons u x),.inr ⟨rfl,0,headed a z⟩⟩
  | .inr _ => (V n r).point

lemma place_rel (a : ℝ × ℝ) (u : S r) (x y : Raw n (S r)) (h : Identify _ _ x y) :
    place a u x = place a u y := by
  cases h with
  | perm z v s =>
    have e := Quot.sound (Identify.perm (X := S r) (shift a (sites z)) (Fin.cons u v) (perm s))
    have eq : (⟨(shift a (sites z)).val ∘ perm s,
        (shift a (sites z)).property.comp (perm s).injective⟩ : Sites (n+1)) =
        shift a (sites ⟨z.val ∘ s,z.property.comp s.injective⟩) := by
      apply Subtype.ext
      exact congrArg (fun f : Fin (n+1) → ℝ × ℝ => fun i => a + f i)
        (cons_perm (0,0) (right ∘ z.val) s)
    rw [cons_perm,eq] at e
    exact Quot.sound e
  | collapse z v i hi =>
    exact Quot.sound (Quot.sound (Identify.collapse (shift a (sites z)) (Fin.cons u v)
      i.succ (by simpa using hi)))

def param (p : D n r) : V n r := Quot.lift (place p.1.1 p.1.2) (place_rel _ _) p.2

lemma param_right (a : ℝ × ℝ) (u : S r) :
    param ((a,u),(power n r).point) = (V n r).point := rfl

lemma param_left (a : ℝ × ℝ) (x : power n r) :
    param ((a,(S r).point),x) = (V n r).point := by
  induction x using Quot.ind with
  | _ y =>
    rcases y with ⟨z,v⟩|_
    · exact Quot.sound (Quot.sound (Identify.collapse (shift a (sites z))
        (Fin.cons (S r).point v) 0 (by simp)))
    · rfl

lemma param_cont : Continuous (param (n := n) (r := r)) := by
  have : CompactSpace (S r) := inferInstanceAs (CompactSpace (P202.Cellular.Sphere (r+1)))
  have : T2Space (S r) := inferInstanceAs (T2Space (P202.Cellular.Sphere (r+1)))
  apply (isQuotientMap_quot_mk (r := Identify n (S r))).continuous_lift_prod_right
  apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  refine ⟨?_,continuous_const⟩
  apply (quotient_q _ _ _ _).continuous.comp
  apply Continuous.subtype_mk
  apply continuous_inl.comp
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) (continuous_pi fun i => ?_)
  · exact continuous_fst.fst.add ((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_sites.comp continuous_snd.fst)))
  · cases i using Fin.cases <;> simp <;> fun_prop


lemma orbit (z w : Sites n) (x y : Fin n → S r)
    (h : (Quot.mk (Identify n (S r)) (.inl (z,x))) = Quot.mk _ (.inl (w,y)))
    (hx : ∀ i, x i ≠ (S r).point) :
    ∃ s : Equiv.Perm (Fin n), w.val = z.val ∘ s ∧ y = x ∘ s := by
  let f : Raw n (S r) → Prop
    | .inl (v,u) => ∃ s : Equiv.Perm (Fin n), v.val = z.val ∘ s ∧ u = x ∘ s
    | .inr _ => False
  have rel (u v) (e : Identify n (S r) u v) : f u = f v := by
    apply propext
    cases e with
    | collapse a b i hi =>
      refine ⟨?_,fun h => False.elim h⟩
      rintro ⟨s,_,hs⟩
      rw [hs] at hi
      exact hx _ hi
    | perm a b t =>
      constructor
      · rintro ⟨s,e₁,e₂⟩
        exact ⟨t.trans s,congrArg (· ∘ t) e₁,congrArg (· ∘ t) e₂⟩
      · rintro ⟨s,e₁,e₂⟩
        change a.val ∘ t = _ at e₁
        exact ⟨t.symm.trans s,funext fun i => by simpa using congrFun e₁ (t.symm i),
          funext fun i => by simpa using congrFun e₂ (t.symm i)⟩
  exact (congrArg (Quot.lift f rel) h).mp ⟨Equiv.refl _,rfl,rfl⟩

lemma direct {a b : ℝ × ℝ} {u v : S r} {z w : Sites n} {x y : Fin n → S r}
    (h : place a u (.inl (z,x)) = place b v (.inl (w,y)))
    (hn : place a u (.inl (z,x)) ≠ (V n r).point) :
    ((a,u),Quot.mk (Identify n (S r)) (.inl (z,x))) = ((b,v),Quot.mk _ (.inl (w,y))) := by
  have hx (i) : (Fin.cons u x : Fin (n+1) → S r) i ≠ (S r).point :=
    fun hi => hn (Quot.sound (Quot.sound (Identify.collapse (shift a (sites z)) _ i hi)))
  obtain ⟨s,hz,hy⟩ := orbit (shift a (sites z)) (shift b (sites w)) _ _
    (congrArg (into (n+1) r true 0) h) hx
  have h0 : s 0 = 0 := by
    by_contra ne
    have hl := headed b w (s.symm 0) (fun he => ne (by simpa using congrArg s he.symm))
    rw [hz,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply] at hl
    exact (headed a z _ ne).not_ge hl.le
  obtain ⟨⟨j,t⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective s
  simp at h0
  subst j
  have ba : b = a := by simpa [shift,sites] using congrFun hz 0
  have vu : v = u := by simpa using congrFun hy 0
  subst b v
  have wz : w.val = z.val ∘ t := by
    funext i
    apply right_inj
    simpa [shift,sites] using congrFun hz i.succ
  have yx : y = x ∘ t := funext fun i => by simpa using congrFun hy i.succ
  have e : w = ⟨z.val ∘ t,z.property.comp t.injective⟩ := Subtype.ext wz
  rw [e,yx]
  exact congrArg (fun q => ((a,u),q)) (Quot.sound (Identify.perm z x t))

lemma fibers (p p' : D n r) (h : param p = param p') (hn : param p ≠ (V n r).point) :
    p = p' := by
  rcases p with ⟨⟨a,u⟩,x⟩
  rcases p' with ⟨⟨b,v⟩,y⟩
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with ⟨z,x⟩|_
  · rcases y with ⟨w,y⟩|_
    · exact direct (z := z) (w := w) (a := a) (b := b) (u := u) (v := v) (x := x) (y := y) h hn
    · exact (hn h).elim
  · exact (hn rfl).elim

lemma base (p : D n r) : param p = (V n r).point ↔
    p.1.2 = (S r).point ∨ p.2 = (power n r).point := by
  rcases p with ⟨⟨a,u⟩,x⟩
  change _ ↔ u = _ ∨ x = _
  refine ⟨?_,fun e => e.elim (fun he => he.symm ▸ param_left a x) (fun he => he.symm ▸ param_right a u)⟩
  obtain ⟨w,rfl⟩ := Quot.exists_rep x
  rcases w with ⟨z,v⟩|_
  · intro h
    have he := (none_iff _).mpr (congrArg (into (n+1) r true 0) h :
      (Quot.mk (Identify _ (S r)) (.inl (shift a (sites z),Fin.cons u v))) = (power (n+1) r).point)
    change rawWord (.inl (shift a (sites z),Fin.cons u v)) = none at he
    rw [rawWord] at he
    split at he
    · rename_i h'
      obtain ⟨i,hi⟩ := h'
      cases i using Fin.cases with
      | zero => exact Or.inl (by simpa using hi)
      | succ i => exact Or.inr (Quot.sound (Identify.collapse z v i (by simpa using hi)))
    · contradiction
  · exact fun _ => Or.inr rfl

def Leads (j : Fin (n+1)) (z : Sites (n+1)) :=
  ∀ k, k ≠ j → (z.val j).1 < (z.val k).1

def reindex (j : Fin (n+1)) (i : Fin n) := Equiv.swap 0 j i.succ

lemma re_ne (j : Fin (n+1)) (i : Fin n) : reindex j i ≠ j := by
  intro he
  have h := congrArg (Equiv.swap 0 j) he
  simp [reindex] at h

def rest {z : Sites (n+1)} {j} (h : Leads j z) : Sites n :=
  ⟨fun i => (Real.log ((z.val (reindex j i)).1 - (z.val j).1),
    (z.val (reindex j i)).2 - (z.val j).2),by
    intro i k e
    apply Fin.succ_injective n
    apply (Equiv.swap 0 j).injective
    apply z.property
    have h' := congrArg right e
    simp only [right,Real.exp_log (sub_pos.mpr (h _ (re_ne j i))),
      Real.exp_log (sub_pos.mpr (h _ (re_ne j k))), Prod.mk.injEq,sub_left_inj] at h'
    exact Prod.ext h'.1 h'.2⟩

lemma restore {z : Sites (n+1)} {j} (h : Leads j z) :
    shift (z.val j) (sites (rest h)) =
      ⟨z.val ∘ Equiv.swap 0 j,z.property.comp (Equiv.swap 0 j).injective⟩ := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => simp [shift,sites]
  | succ i =>
    change z.val j + (sites (rest h)).val i.succ = z.val (reindex j i)
    simp [sites,right,rest,Real.exp_log (sub_pos.mpr (h _ (re_ne j i)))]
    ext <;> simp

def unpack {z : Sites (n+1)} {j} (h : Leads j z) (v : Fin (n+1) → S r) : D n r :=
  ((z.val j,v j),Quot.mk _ (.inl (rest h,v ∘ reindex j)))

lemma restore_param {z : Sites (n+1)} {j} (h : Leads j z) (v : Fin (n+1) → S r) :
    into _ _ _ _ (param (unpack h v)) = Quot.mk _ (.inl (z,v)) := by
  change Quot.mk (Identify _ (S r)) (.inl (shift (z.val j) (sites (rest h)),
    Fin.cons (v j) (v ∘ reindex j))) = _
  have e : (Fin.cons (v j) (v ∘ reindex j) : Fin (n+1) → S r) = v ∘ Equiv.swap 0 j := by
    funext i
    cases i using Fin.cases <;> simp [reindex]
  rw [restore,e]
  exact (Quot.sound (Identify.perm z v (Equiv.swap 0 j))).symm

lemma getLeader {z : Sites (n+1)} (h : allowed true 0 z) : ∃ j, Leads j z := by
  rcases h with h|h
  · have h' : (coords z).card ≤ n+1 := by simpa [coords] using
      (Finset.card_image_le (s := Finset.univ) (f := fun i => (z.val i).1))
    omega
  · exact h.2

def splitPiece : Pieces (n+1) r true 0 → D n r
  | ⟨.inl (z,v),h⟩ => unpack (getLeader (z := z) h).choose_spec v
  | ⟨.inr _,_⟩ => ((0,(S r).point),(power n r).point)

lemma split_eq : param ∘ splitPiece = q (n := n+1) (r := r) (b := true) (i := 0) := by
  funext p
  revert p
  rintro ⟨⟨z,v⟩|_,h⟩
  · apply into_inj
    exact restore_param (getLeader (z := z) h).choose_spec v
  · rfl

abbrev Patch (r : ℕ) (j : Fin (n+1)) :=
  {p : Sites (n+1) × (Fin (n+1) → S r) | Leads j p.1}

def includePatch (j : Fin (n+1)) (p : Patch r j) : Pieces (n+1) r true 0 :=
  ⟨.inl p.val,.inr ⟨rfl,j,p.property⟩⟩

lemma open_patch (j : Fin (n+1)) :
    IsOpenEmbedding (includePatch (r := r) j) := by
  have h : Set.MapsTo Sum.inl (Patch r j)
      {u : Raw (n+1) (S r) | allowedRaw true 0 u} :=
    fun _ hp => Or.inr ⟨rfl,j,hp⟩
  apply IsOpenEmbedding.inl.restrict h
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have c (k) : Continuous (fun v : Sites (n+1) × (Fin (n+1) → S r) => (v.1.val k).1) :=
    ((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).fst
  apply eventually_all.mpr
  intro k
  by_cases he : k = j
  · simp [he]
  exact ((isOpen_lt (c j) (c k)).eventually_mem (hp k he)).mono fun _ e _ => e

lemma cont_patch (j : Fin (n+1)) :
    Continuous (splitPiece ∘ includePatch (r := r) j) := by
  have e : splitPiece ∘ includePatch (r := r) j =
      fun p : Patch r j => unpack (z := p.val.1) p.property p.val.2 := by
    funext p
    let h := getLeader (z := p.val.1) (.inr ⟨rfl,j,p.property⟩)
    have he : h.choose = j := by
      by_contra ne
      exact (h.choose_spec _ (Ne.symm ne)).not_ge (p.property _ ne).le
    change unpack h.choose_spec p.val.2 = _
    generalize_proofs hh
    congr
  rw [e]
  have c (k) : Continuous (fun v : Patch r j => v.val.1.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val.fst)
  have d (k) : Continuous (fun v : Patch r j => v.val.2 k) :=
    (continuous_apply k).comp continuous_subtype_val.snd
  refine Continuous.prodMk ((c j).prodMk (d j)) ?_
  apply continuous_quot_mk.comp
  apply continuous_inl.comp
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    (continuous_pi fun i => d _)
  exact (((c _).fst.sub (c j).fst).log (fun p => (sub_pos.mpr
    (p.property _ (re_ne j i))).ne')).prodMk ((c _).snd.sub (c j).snd)

lemma cont_split : Continuous (splitPiece (n := n) (r := r)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨z,v⟩|u,h⟩
  · obtain ⟨j,hj⟩ := getLeader (z := z) h
    let p : Patch r j := ⟨(z,v),hj⟩
    change Tendsto splitPiece (𝓝 (includePatch j p)) _
    rw [← (open_patch j).map_nhds_eq,tendsto_map'_iff]
    exact (cont_patch j).continuousAt
  · have f : Set.MapsTo Sum.inr (Set.univ : Set Unit)
        {u : Raw (n+1) (S r) | allowedRaw true 0 u} := fun _ _ => trivial
    have e := IsOpenEmbedding.inr.restrict f isOpen_univ
    change Tendsto splitPiece (𝓝 (f.restrict _ _ _ ⟨u,trivial⟩)) _
    rw [← e.map_nhds_eq,tendsto_map'_iff]
    exact tendsto_const_nhds

lemma param_quot : IsQuotientMap (param (n := n) (r := r)) :=
  IsQuotientMap.of_comp cont_split param_cont (by rw [split_eq]; exact quotient_q _ _ _ _)

lemma descend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} (hf : IsQuotientMap f) (g : X → Z) (hg : Continuous g)
    (h : ∀ p p', f p = f p' → g p = g p') :
    ∃ k : C(Y,Z), ∀ p, k (f p) = g p := by
  let k (y : Y) := g (hf.surjective y).choose
  have e (p) : k (f p) = g p := h _ _ (hf.surjective _).choose_spec
  exact ⟨⟨k,hf.continuous_iff.mpr (by rw [show k ∘ f = g from funext e]; exact hg)⟩,e⟩

lemma cube_cont (r : ℕ) (X : BasedSpace.{0}) :
    Continuous (Function.uncurry (cubeEval r X)) := by
  induction r generalizing X with
  | zero => exact continuous_snd
  | succ r ih =>
    let f (p : UnitCube (r+1) × X) : UnitCube r × suspension X :=
      ((fun i => p.1 i.succ),suspMk X (p.1 0) p.2)
    have hf : Continuous f := (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
      ((continuous_suspMk X).comp (f := fun p : UnitCube (r+1) × X => (p.1 0,p.2)) (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd))
    exact (ih (suspension X)).comp hf

lemma cube_pt (r : ℕ) (X : BasedSpace.{0}) (t : UnitCube r) (x : X)
    (h : t ∈ CubeBoundary r ∨ x = X.point) :
    cubeEval r X t x = (suspension^[r] X).point := by
  induction r generalizing X with
  | zero =>
    rcases h with ⟨i,_⟩|h
    · exact Fin.elim0 i
    · exact h
  | succ r ih =>
    apply ih (suspension X)
    rcases h with ⟨i,hi⟩|rfl
    · cases i using Fin.cases with
      | zero =>
        right
        rcases hi with hi|hi
        · rw [hi,Cofiber.susZero]
        · rw [hi,Cofiber.susOne]
      | succ i => exact Or.inl ⟨i,hi⟩
    · exact Or.inr (Cofiber.susPt _ _)

lemma sphere_eval (r : ℕ) (X : BasedSpace.{0}) (q : C(UnitCube r,S r))
    (hq : IsQuotientMap q)
    (hb : ∀ t, q t = (S r).point ↔ t ∈ CubeBoundary r)
    (hf : ∀ s t, q s = q t → s = t ∨ q s = (S r).point) :
    ∃ e : C(S r × X,suspension^[r] X), (∀ t x, e (q t,x) = cubeEval r X t x) ∧
      ∀ a x, a = (S r).point ∨ x = X.point → e (a,x) = (suspension^[r] X).point := by
  have : T2Space (S r) := inferInstanceAs (T2Space (P202.Cellular.Sphere (r+1)))
  have hp := q.continuous.isProperMap.prodMap (isProperMap_id (X := X))
  have hq' := hp.isClosedMap.isQuotientMap hp.continuous (hq.surjective.prodMap Function.surjective_id)
  have he (p p' : UnitCube r × X) (h : Prod.map q id p = Prod.map q id p') :
      cubeEval r X p.1 p.2 = cubeEval r X p'.1 p'.2 := by
    rcases p with ⟨t,x⟩
    rcases p' with ⟨s,y⟩
    simp only [Prod.map,id,Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    rcases hf t s h with rfl|h'
    · rfl
    exact (cube_pt _ _ _ _ (.inl ((hb t).mp h'))).trans
      (cube_pt _ _ _ _ (.inl ((hb s).mp (h.symm.trans h')))).symm
  obtain ⟨e,he⟩ := descend hq' _ (cube_cont r X) he
  refine ⟨e,fun t x => he (t,x),fun a x h => ?_⟩
  obtain ⟨t,rfl⟩ := hq.surjective a
  exact (he (t,x)).trans (cube_pt _ _ _ _ (h.imp_left (hb t).mp))

lemma retract (n r : ℕ) (hr : 1 ≤ r) :
    ∃ (f : BasedMap (suspension^[r] (power n r)) (V n r))
      (g : BasedMap (V n r) (suspension^[r] (power n r))),
      Function.LeftInverse g f ∧
      ∀ p : D n r, f (g (param p)) = param ((0,p.1.2),p.2) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison.{0} r
    let X := power n (r+1)
    obtain ⟨e,he,ep⟩ := sphere_eval (r+1) X q hq hb hf
    let A (p : UnitCube (r+1) × X) := param ((0,q p.1),p.2)
    have ca : Continuous A := param_cont.comp
      ((continuous_const.prodMk (q.continuous.comp continuous_fst)).prodMk continuous_snd)
    have ha (t x) (h : t ∈ CubeBoundary (r+1) ∨ x = X.point) :
        A (t,x) = (V n (r+1)).point := (base _).mpr (h.imp_left (hb t).mpr)
    obtain ⟨f,hf'⟩ := (cubeDesc (r+1) X).2 _ ⟨_,ca⟩ ha
    let B (p : D n (r+1)) := e (p.1.2,p.2)
    have cb : Continuous B := e.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
    have rel (p p') (h : param p = param p') : B p = B p' := by
      by_cases hn : param p = (V n (r+1)).point
      · exact (ep _ _ ((base p).mp hn)).trans (ep _ _ ((base p').mp (h.symm.trans hn))).symm
      · exact congrArg B (fibers _ _ h hn)
    obtain ⟨g,hg⟩ := descend param_quot B cb rel
    have gp : g (V n (r+1)).point = (suspension^[r+1] X).point :=
      (hg ((0,(S _).point),X.point)).trans (ep _ _ (.inr rfl))
    refine ⟨f,⟨g,gp⟩,?_,?_⟩
    · intro y
      obtain ⟨⟨t,x⟩,rfl⟩ := (cubeDesc (r+1) X).1 y
      change g (f (cubeEval (r+1) X t x)) = _
      rw [hf']
      exact (hg ((0,q t),x)).trans (he t x)
    · rintro ⟨⟨a,u⟩,x⟩
      obtain ⟨t,rfl⟩ := hq.surjective u
      change f (g (param ((a,q t),x))) = _
      rw [hg]
      change f (e (q t,x)) = _
      rw [he]
      exact hf' t x

lemma slide (k : BasedMap (V n r) (V n r))
    (hk : ∀ p : D n r, k (param p) = param ((0,p.1.2),p.2)) :
    k.hom.HomotopicRel (BasedMap.id (V n r)).hom {(V n r).point} := by
  let F (t : I) (p : D n r) := param (((t : ℝ) • p.1.1,p.1.2),p.2)
  have hb (t : I) (p : D n r) (h : param p = (V n r).point) :
      F t p = (V n r).point := (base _).mpr ((base p).mp h)
  have rel (t : I) (p p' : D n r) (h : param p = param p') : F t p = F t p' := by
    by_cases he : param p = (V n r).point
    · exact (hb t p he).trans (hb t p' (h.symm.trans he)).symm
    exact congrArg (F t) (fibers _ _ h he)
  let H (p : I × V n r) := F p.1 (param_quot.surjective p.2).choose
  have eq (t : I) (p : D n r) : H (t,param p) = F t p :=
    rel t _ _ (param_quot.surjective _).choose_spec
  have c : Continuous H := by
    apply param_quot.continuous_lift_prod_right
    simp only [eq]
    exact param_cont.comp (((continuous_fst.subtype_val.smul continuous_snd.fst.fst).prodMk
      continuous_snd.fst.snd).prodMk continuous_snd.snd)
  refine ⟨⟨⟨⟨H,c⟩,?_,?_⟩,?_⟩⟩
  · intro x
    obtain ⟨p,rfl⟩ := param_quot.surjective x
    change H (0,param p) = k (param p)
    rw [eq,hk]
    simp [F]
  · intro x
    obtain ⟨p,rfl⟩ := param_quot.surjective x
    change H (1,param p) = param p
    rw [eq]
    simp [F]
  · rintro t x (rfl : x = (V n r).point)
    exact (hb t _ (param_quot.surjective _).choose_spec).trans k.point_eq.symm

open JointGeometry.StableModels

lemma stable_retract {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) (g : BasedMap Y.val X.val)
    (l : Function.LeftInverse g f)
    (h : (f.comp g).hom.HomotopicRel (BasedMap.id Y.val).hom {Y.val.point}) :
    Nonempty (spectrum X.val X.property ≅ spectrum Y.val Y.property) := by
  refine ⟨⟨L.map (freeMap (X := X) (Y := Y) f),L.map (freeMap (X := Y) (Y := X) g),?_,?_⟩⟩
  · rw [← Functor.map_comp,← L.map_id]
    apply congrArg L.map
    apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := X.val)
    exact l
  · rw [← Functor.map_comp,← L.map_id]
    have comp : freeMap (X := Y) (Y := X) g ≫ freeMap (X := X) (Y := Y) f =
        freeMap (X := Y) (Y := Y) (f.comp g) := by
      apply ObjectProperty.hom_ext convenientStages
      apply Triangles.free_ext (X := Y.val)
      exact fun _ => rfl
    have ident : 𝟙 (IndexGeometry.TOP05.Sequential.suspensionSpectrumOf Y) =
        freeMap (X := Y) (Y := Y) (.id Y.val) := by
      apply ObjectProperty.hom_ext convenientStages
      apply Triangles.free_ext (X := Y.val)
      exact fun _ => rfl
    rw [comp,ident]
    exact localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy h.some)

theorem initial (hr : 1 ≤ r) (h : IsCGWH (power n r)) (h' : IsCGWH (power (n+1) r)) :
    Nonempty (susp r (P r n h) ≅ spectrum _ (stageCG h' true 0)) := by
  let X : Spaces.Objects.{0} := ⟨power n r,h⟩
  let Y : Spaces.Objects.{0} := ⟨suspension^[r] (power n r),iterCG _ h r⟩
  obtain ⟨f,g,l,e⟩ := retract n r hr
  obtain ⟨a⟩ := free_shift_iso (X := X) (Y := Y) (m := r) (Homeomorph.refl _) rfl
  obtain ⟨b⟩ := stable_retract (X := Y) (Y := obj h' true 0) f g l (slide _ e)
  exact ⟨a.symm ≪≫ b⟩

end IndexGeometry.TOP05.JamesWeights.Columns.Sector

namespace IndexGeometry.TOP05.JamesWeights.Columns
open JamesSplittingSpec JamesWeightsSpec

theorem incidenceReduction
    (inc : ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m →
      ∀ (n : ℕ) (h : IsCGWH (power n (2*m-1))) (b : Bool),
        (b = false → 1 < n) → (b = true → 0 < n) → (tower h b).Incidences n b) :
    JamesWeightsSpec.result := by
  apply openStageReduction
  intro a m hm h
  exact ⟨fun n hn => inc m hm n (h n) false (fun _ => hn) (by simp),
    fun n => ⟨inc m hm _ (h (n+1)) true (by simp) (by simp),
      Sector.initial (by omega) (h n) (h (n+1))⟩⟩

end IndexGeometry.TOP05.JamesWeights.Columns


namespace IndexGeometry.TOP05.JamesWeights
open JamesSplittingSpec Columns

/-- Regroup the integral splitting after localization. The absolute column
complex handles the omitted weights. Its relative version compares weights
p*i and p*i+1 by the open subset with a unique leftmost point. -/
theorem result : JamesWeightsSpec.result := by
  apply incidenceReduction
  intro a m hm n h b hfull hrel
  have hn : (if b then 0 else 1) < n := by
    cases b
    · exact hfull rfl
    · exact hrel rfl
  obtain ⟨S,g,hg,hd⟩ := Columns.incidence m hm n b hn h (stageCG h b) Strict.T Strict.α
  exact ⟨S,fun i => ⟨g i,(hg i).some⟩,hd⟩

end IndexGeometry.TOP05.JamesWeights
