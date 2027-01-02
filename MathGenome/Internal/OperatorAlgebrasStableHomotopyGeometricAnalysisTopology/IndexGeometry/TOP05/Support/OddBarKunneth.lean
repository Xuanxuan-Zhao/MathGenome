import Mathlib.LinearAlgebra.TensorProduct.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarKunneth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {p n i j : ℕ}

private lemma finite_lists {α : Type} (w : α → ℕ) (pos : ∀ a, 0 < w a)
    (small : ∀ k, {a | w a ≤ k}.Finite) (k : ℕ) :
    {l | (List.map w l).sum ≤ k}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    rintro (_ | ⟨a,l⟩) h
    · rfl
    · change w a + (l.map w).sum ≤ 0 at h
      have := pos a
      omega
  | succ k ih =>
    apply (((small (k+1)).prod ih).image (fun z => z.1 :: z.2) |>.insert []).subset
    rintro (_ | ⟨a,l⟩) h
    · exact Set.mem_insert _ _
    · change w a + (l.map w).sum ≤ k+1 at h
      have := pos a
      exact Set.mem_insert_of_mem _ ⟨(a,l), ⟨show w a ≤ k+1 by omega,
        show (l.map w).sum ≤ k by omega⟩, rfl⟩

lemma finite_monomials (hp : Nat.Prime p) (ho : Odd p) (hn : 0 < n) (j : ℕ) :
    Finite (Monomial p n j) := by
  have h2 : p ≠ 2 := by obtain ⟨a,ha⟩ := ho; omega
  have bound (a : ℕ) : 0 < UniversalHomologySpec.shift p a ∧ a ≤ UniversalHomologySpec.shift p a := by
    rw [UniversalHomologySpec.shift, ite_eq_right h2]
    split
    · omega
    · have := Nat.le_mul_of_pos_right (2*a) (show 0 < p-1 by have := hp.two_le; omega)
      omega
  have hw (l : Word) : weight p l = (l.map (UniversalHomologySpec.shift p)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [weight, ih]
  have hdeg (k : ℕ) : {a | degree p n a ≤ k}.Finite := by
    apply (finite_lists (UniversalHomologySpec.shift p) (fun a => (bound a).1) (fun d =>
      (Set.finite_Iic d).subset (fun a h => (bound a).2.trans h)) k).subset
    intro a h
    change (a.map (UniversalHomologySpec.shift p)).sum ≤ k
    rw [← hw]
    exact (Nat.le_add_left _ _).trans (show n + weight p a ≤ k from h)
  have h := finite_lists (degree p n) (fun a => Nat.add_pos_left hn _) hdeg j
  exact h.subset (fun a ha => le_of_eq (show total p n a = j from ha.2.2.2))

variable (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)

lemma finite_old (hp : Nat.Prime p) (ho : Odd p) (hn : 0 < n)
    (h : ∀ d, BasisAt (monomialValue (d := d) c A x)) (d : ℕ) :
    Finite (Group p n d) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let := finite_monomials hp ho hn d
  let := Fintype.ofFinite (Monomial p n d)
  exact Finite.of_surjective _ (h d).2.surjective

lemma finite_old_field [Fact (Nat.Prime p)] (ho : Odd p) (hn : 0 < n)
    (h : ∀ d, BasisAt (monomialValue (d := d) c A x))
    (e : ProductTheorems.CohComparison.{0,0} (ZMod p)) :
    ProductTheorems.finiteCohomology (ZMod p) (space p n) := by
  intro d
  let := finite_old c A x Fact.out ho hn h d
  let := Finite.of_surjective _ (e (space p n) d).surjective
  exact Module.Finite.of_finite

open CategoryTheory Opposite
open scoped Simplicial
open Linearize.Real (chart_map chart_surj)
variable {X Y : BasedSpace.{0}}

lemma projection_insert (M : Bar.Model (ZMod p) n)
    (v : ∀ i, (T M.D i).obj (op ⦋0⦌))
    (q : ∀ i, Fin i → (T M.D i ⟶ Bar.underlying M.D))
    (π : ∀ i, Fin i → BasedMap (RealRow v i) (K (ZMod p) n))
    (s : ∀ i, Fin (i+1) → BasedMap (RealRow v i) (RealRow v (i+1)))
    (hπ : ∀ i r z, π i r z = M.h (SSet.toTop.map (q i r) z))
    (hs : ∀ i r z, s i r z = SSet.toTop.map (insertMap M.D r) z)
    (hz : ∀ i (r : Fin (i+1)) l z,
      (show M.D.obj l from (q (i+1) r).app l ((insertMap M.D r).app l z)) = 0)
    (i : ℕ) (r : Fin (i+1)) (z : RealRow v i) :
    ((π (i+1) r).comp (s i r)) z = (K (ZMod p) n).point := by
  change π (i+1) r (s i r z) = _
  rw [hπ, hs]
  obtain ⟨l,u,t,e⟩ := chart_surj (T M.D i) z
  rw [← e, chart_map, chart_map]
  exact (congrArg (fun w : M.D.obj l =>
    M.h (LinearizeSpec.atSimplex (Bar.underlying M.D) l w t)) (hz i r l u)).trans (M.zero l t)

private lemma grade_zero {d : ℕ} (h : d = j) :
    regrade (P := pt X) (C := ZMod p) h 0 = 0 := by
  subst j
  rfl

lemma slots_zero (b : Cups p (pt X)) (l : List (Slot p n))
    (π : Fin l.length → BasedMap X (K (ZMod p) n))
    (r : Fin l.length) (hr : ∀ d y, pullH (π r) (ZMod p) d y = 0) :
    slots c A x b l π = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil =>
      have er : r = 0 := Fin.eq_zero (show Fin 1 from r)
      subst r
      rw [slots, hr, grade_zero]
    | cons t l =>
      rw [slots]
      refine Fin.cases ?_ (fun k => ?_) r hr
      · intro h
        rw [h, map_zero]
        rfl
      · intro h
        rw [ih (fun k => π k.succ) k h, map_zero]

open MonoidalCategory CartesianMonoidalCategory

section Geometry
variable (D : Bar.Simp) (q : ∀ i, Fin i → (T D i ⟶ Bar.underlying D))
  (hq : ∀ i l, Function.Bijective (fun z : (T D i).obj l =>
    fun r => (show D.obj l from (q i r).app l z)))

include hq in
lemma tail_exists (i : ℕ) :
    ∃ t : T D (i+1) ⟶ T D i, ∀ a : Fin i, t ≫ q i a = q (i+1) a.succ := by
  let e (l : SimplexCategoryᵒᵖ) := Equiv.ofBijective _ (hq i l)
  let f (l : SimplexCategoryᵒᵖ) (z : (T D (i+1)).obj l) :=
    (e l).symm (fun a => (q (i+1) a.succ).app l z)
  have hf (l) (z : (T D (i+1)).obj l) (a : Fin i) :
      (q i a).app l (f l z) = (q (i+1) a.succ).app l z :=
    congrFun ((e l).apply_symm_apply _) a
  refine ⟨{ app := fun l => ↾(f l), naturality := ?_ }, ?_⟩
  · intro l m g
    apply ConcreteCategory.hom_ext
    intro z
    apply (hq i m).1
    funext a
    change (q i a).app m (f m ((T D (i+1)).map g z)) =
      (q i a).app m ((T D i).map g (f l z))
    rw [hf, show ∀ w, (q i a).app m ((T D i).map g w) =
      (Bar.underlying D).map g ((q i a).app l w) from
      fun w => CategoryTheory.congr_fun ((q i a).naturality g) w, hf]
    exact CategoryTheory.congr_fun ((q (i+1) a.succ).naturality g) z
  · intro a
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    exact hf l z a

include hq in
lemma row_iso (i : ℕ) (t : T D (i+1) ⟶ T D i)
    (ht : ∀ a : Fin i, t ≫ q i a = q (i+1) a.succ) :
    IsIso (lift (q (i+1) 0) t) := by
  have he (a : Fin i) (l) (z : (T D (i+1)).obj l) :
      (q i a).app l (t.app l z) = (q (i+1) a.succ).app l z :=
    CategoryTheory.congr_fun (NatTrans.congr_app (ht a) l) z
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun z : (T D (i+1)).obj l =>
    ((q (i+1) 0).app l z, t.app l z))
  constructor
  · intro z w h
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
    apply (hq (i+1) l).1
    funext a
    refine Fin.cases h₀ (fun k => ?_) a
    exact (he k l z).symm.trans ((congrArg ((q i k).app l) h₁).trans (he k l w))
  · rintro ⟨u,v⟩
    obtain ⟨z,hz⟩ := (hq (i+1) l).2 (Fin.cons u (fun a => (q i a).app l v))
    refine ⟨z,Prod.ext (congrFun hz 0) ?_⟩
    apply (hq i l).1
    funext a
    exact (he a l z).trans (by simpa using congrFun hz a.succ)

end Geometry

open Linearize.Real (R pairIso simultaneous)
open KTheoryFoundations.TopologyModelSpec (compactlyGeneratedProduct)
open KTheoryFoundations.Topology (realizationProduct)

lemma realized_split (D : Bar.Simp) (q : ∀ i, Fin i → (T D i ⟶ Bar.underlying D))
    (hq : ∀ i l, Function.Bijective (fun z : (T D i).obj l =>
      fun r => (show D.obj l from (q i r).app l z))) (i : ℕ) :
    ∃ (t : T D (i+1) ⟶ T D i)
      (e : R (T D (i+1)) ≅ compactlyGeneratedProduct (R (Bar.underlying D)) (R (T D i))),
      (∀ a : Fin i, t ≫ q i a = q (i+1) a.succ) ∧
      ∀ z, e.hom z = (SSet.toTop.map (q (i+1) 0) z, SSet.toTop.map t z) := by
  obtain ⟨t,ht⟩ := tail_exists D q hq i
  let f := lift (q (i+1) 0) t
  let : IsIso f := row_iso D q hq i t ht
  refine ⟨t,SSet.toTop.mapIso (asIso f) ≪≫ pairIso _ _,ht,?_⟩
  intro z
  change (pairIso _ _).hom (SSet.toTop.map f z) = _
  refine ((realizationProduct _ _).choose_spec (SSet.toTop.map f z)).trans ?_
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  simp [f]

lemma zero_row_single (D : Bar.Simp) (q : ∀ i, Fin i → (T D i ⟶ Bar.underlying D))
    (hq : ∀ i l, Function.Bijective (fun z : (T D i).obj l =>
      fun r => (show D.obj l from (q i r).app l z))) :
    Subsingleton (R (T D 0)) := by
  constructor
  intro x y
  obtain ⟨l,u,v,t,rfl,rfl⟩ := simultaneous x y
  have e : u = v := (hq 0 l).1 (funext fun r => Fin.elim0 r)
  rw [e]

lemma empty_basis (p n : ℕ) (hj : 0 < j) : IsEmpty (Basis p n 0 j) := by
  constructor
  rintro ⟨l,h,e⟩
  rw [List.length_eq_zero_iff.mp h] at e
  exact hj.ne (show 0 = j from e)

open private val_injective from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation

lemma pull_point_cochain (f : X.space ⟶ Y.space) (hf : ∀ z, f z = Y.point)
    (a : (RC (pt Y) (ZMod p)).cycles (j : ℤ)) :
    pull f (rVal (pt Y) (ZMod p) j a) = 0 := by
  let g : X.space ⟶ (pt Y).sub :=
    TopCat.ofHom ⟨fun z => ⟨f z,hf z⟩, f.hom.continuous.subtype_mk _⟩
  change pull (g ≫ (pt Y).inclusion) _ = _
  rw [← RelativeLaws.pull_comp, RelativeLaws.vanishing]
  rfl

lemma pull_point (f : BasedMap X Y) (hf : ∀ z, f z = Y.point)
    (j : ℕ) (y : H Y (ZMod p) j) :
    pullH f (ZMod p) j y = 0 := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt Y) (ZMod p) j y
  unfold pullH
  rw [RelativeLaws.rClass_pull]
  refine Eq.trans ?_ (map_zero (rClass (pt X) (ZMod p) j))
  apply congrArg
  apply val_injective
  rw [RelativeLaws.rVal_pull, map_zero]
  exact pull_point_cochain (pointed f).map hf a

lemma cohomology_single (hX : Subsingleton X) (y : H X (ZMod p) j) : y = 0 := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) j y
  refine Eq.trans ?_ (map_zero (rClass (pt X) (ZMod p) j))
  apply congrArg
  apply val_injective
  rw [map_zero]
  have h := pull_point_cochain (X := X) (Y := X) (j := j) (𝟙 X.space)
    (fun z => hX.elim z X.point) a
  unfold pull at h
  rw [P202.SingularChains.chainMap_id] at h
  exact h

lemma basis_zero (hj : 0 < j) (hX : Subsingleton X)
    (b : Cups p (pt X)) (π : Fin 0 → BasedMap X (K (ZMod p) n)) :
    Function.Bijective (eval (j := j) c A x b π) := by
  let := empty_basis p n hj
  constructor
  · intro u w _
    exact Subsingleton.elim _ _
  · intro y
    exact ⟨0,(eval_zero c A x b π).trans (cohomology_single hX y).symm⟩

lemma eval_point (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n))
    (r : Fin i) (hr : ∀ z, π r z = (K (ZMod p) n).point) (w : V p n i j) :
    eval c A x b π w = 0 := by
  unfold eval Finsupp.sum
  apply Finset.sum_eq_zero
  intro u _
  have e : value c A x b π u = 0 := by
    unfold value
    rw [slots_zero c A x b _ _ (Fin.cast u.property.1.symm r) ?_, grade_zero]
    intro d y
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact pull_point _ hr d y
  dsimp only
  rw [e, smul_zero]

lemma eval_normalized {Z : ℕ → BasedSpace.{0}}
    (b : ∀ i, Cups p (pt (Z i))) (hb : ∀ i, IsCup (b i))
    (π : ∀ i, Fin i → BasedMap (Z i) (K (ZMod p) n))
    (s : ∀ i, Fin (i+1) → BasedMap (Z i) (Z (i+1)))
    (hz : ∀ i r z, ((π (i+1) r).comp (s i r)) z = (K (ZMod p) n).point)
    (i : ℕ) (w : V p n i j) :
    InsertionKernel s i (eval c A x (b i) (π i) w) := by
  cases i with
  | zero => exact True.intro
  | succ i =>
    intro r
    rw [eval_natural c A x _ _ (b i) (hb _) (hb i)]
    exact eval_point c A x _ _ r (hz i r) w

def singletonSlot (m : Monomial p n j) : Basis p n 1 j :=
  ⟨[⟨j,m⟩],rfl, by simp⟩

lemma singleton_bijective : Function.Bijective (@singletonSlot p n j) := by
  constructor
  · intro u v h
    have e : [Sigma.mk j u] = [Sigma.mk j v] := congrArg Subtype.val h
    simpa using e
  · rintro ⟨l,h,e⟩
    obtain ⟨⟨d,m⟩,rfl⟩ := List.length_eq_one_iff.mp h
    simp at e
    subst d
    exact ⟨m,rfl⟩

lemma value_singleton (b : Cups p (pt X)) (π : Fin 1 → BasedMap X (K (ZMod p) n))
    (m : Monomial p n j) :
    value c A x b π (singletonSlot m) = pullH (π 0) (ZMod p) j (monomialValue c A x m) := by
  simp [value, singletonSlot, slots, regrade]

lemma basis_one (b : Cups p (pt X)) (π : Fin 1 → BasedMap X (K (ZMod p) n))
    (h : BasisAt (monomialValue (d := j) c A x))
    (hπ : Function.Bijective (pullH (π 0) (ZMod p) j)) :
    Function.Bijective (eval (j := j) c A x b π) := by
  let e := Equiv.ofBijective (@singletonSlot p n j) singleton_bijective
  let E : (Monomial p n j →₀ ZMod p) ≃+ V p n 1 j := Finsupp.domCongr e
  have he : Function.Bijective (eval c A x b π ∘ E) := by
    have eq : eval c A x b π ∘ E = fun u : Monomial p n j →₀ ZMod p =>
        pullH (π 0) (ZMod p) j (u.sum fun a r => r.val • monomialValue c A x a) := by
      funext u
      change (Finsupp.equivMapDomain e u).sum (fun s r => r.val • value c A x b π s) = _
      rw [Finsupp.sum_equivMapDomain]
      simp only [Finsupp.sum, map_sum, map_nsmul]
      apply Finset.sum_congr rfl
      intro m _
      exact congrArg (fun y : H X (ZMod p) j => (u m).val • y)
        (value_singleton c A x b π m)
    rw [eq]
    exact hπ.comp h.2
  have eq : (eval c A x b π ∘ E) ∘ E.symm = eval c A x b π := by
    funext a
    simp
  rw [← eq]
  exact he.comp E.symm.bijective


lemma pull_identity (f : BasedMap X X) (hf : ∀ z, f z = z)
    (y : H X (ZMod p) j) : pullH f (ZMod p) j y = y := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) j y
  unfold pullH
  rw [RelativeLaws.rClass_pull]
  apply congrArg
  apply val_injective
  rw [RelativeLaws.rVal_pull]
  have e : (pointed f).map = 𝟙 X.space := ConcreteCategory.hom_ext _ _ hf
  unfold pull
  rw [e,P202.SingularChains.chainMap_id]
  rfl

lemma pull_homeo (f : BasedMap X Y) (e : X ≃ₜ Y)
    (hf : ∀ z, f z = e z) (p j : ℕ) :
    Function.Bijective (pullH f (ZMod p) j) := by
  let g : BasedMap Y X := ⟨⟨e.symm,e.symm.continuous⟩, by
    change e.symm Y.point = X.point
    rw [← f.point_eq,hf,e.symm_apply_apply]⟩
  have h₁ : ∀ z, (g.comp f) z = z := fun z =>
    (congrArg e.symm (hf z)).trans (e.symm_apply_apply z)
  have h₂ : ∀ z, (f.comp g) z = z := fun z =>
    (hf (g z)).trans (e.apply_symm_apply z)
  refine Function.bijective_iff_has_inverse.mpr ⟨pullH g (ZMod p) j,?_,?_⟩
  · intro z
    rw [← EMNormalization.pull_comp, pull_identity _ h₂]
  · intro z
    rw [← EMNormalization.pull_comp, pull_identity _ h₁]

section Rows
variable (M : Bar.Model (ZMod p) n)
    (v : ∀ i, (T M.D i).obj (op ⦋0⦌))
    (q : ∀ i, Fin i → (T M.D i ⟶ Bar.underlying M.D))
    (π : ∀ i, Fin i → BasedMap (RealRow v i) (K (ZMod p) n))
    (s : ∀ i, Fin (i+1) → BasedMap (RealRow v i) (RealRow v (i+1)))
    (hπ : ∀ i r z, π i r z = M.h (SSet.toTop.map (q i r) z))
    (hs : ∀ i r z, s i r z = SSet.toTop.map (insertMap M.D r) z)
    (hq : ∀ i l, Function.Bijective (fun z : (T M.D i).obj l =>
      fun r => (show M.D.obj l from (q i r).app l z)))
    (hz : ∀ i (r : Fin (i+1)) l z,
      (show M.D.obj l from (q (i+1) r).app l ((insertMap M.D r).app l z)) = 0)
    (b : ∀ i, Cups p (pt (RealRow v i))) (hb : ∀ i, IsCup (b i))

include hπ hq in
lemma one_projection (j : ℕ) : Function.Bijective (pullH (π 1 0) (ZMod p) j) := by
  have hi : IsIso (q 1 0) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro z w h
      apply (hq 1 l).1
      funext r
      rw [Fin.eq_zero r]
      exact h
    · intro y
      obtain ⟨z,e⟩ := (hq 1 l).2 (fun _ => y)
      exact ⟨z,congrFun e 0⟩
  exact pull_homeo (π 1 0)
    ((TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (q 1 0)))).trans M.h) (hπ 1 0) _ _

include hπ hs hz hb in
lemma image_subset (w : V p n i j) :
    InsertionKernel s i (eval c A x (b i) (π i) w) :=
  eval_normalized c A x b hb π s (projection_insert M v q π s hπ hs hz) i w

include hπ hs hz hb hq in
lemma basis_small (h : ∀ d, BasisAt (monomialValue (d := d) c A x))
    (hj : 0 < j) (hi : i ≤ 1) :
    Function.Injective (eval (j := j) c A x (b i) (π i)) ∧
    ∀ y : H (RealRow v i) (ZMod p) j, InsertionKernel s i y ↔
      ∃ w, eval c A x (b i) (π i) w = y := by
  have bij : Function.Bijective (eval (j := j) c A x (b i) (π i)) := by
    interval_cases i
    · exact basis_zero c A x hj (zero_row_single M.D q hq) _ _
    · exact basis_one c A x _ _ (h j) (one_projection M v q π hπ hq j)
  refine ⟨bij.1,fun y => ⟨fun _ => bij.2 y,?_⟩⟩
  rintro ⟨w,rfl⟩
  exact image_subset c A x M v q π s hπ hs hz b hb w

variable (ho : ∀ i (r : Fin (i+1)) l z (a : Fin i),
    (q (i+1) (r.succAbove a)).app l ((insertMap M.D r).app l z) = (q i a).app l z)

include hπ hs ho in
lemma projection_other (i : ℕ) (r : Fin (i+1)) (a : Fin i) (z : RealRow v i) :
    π (i+1) (r.succAbove a) (s i r z) = π i a z := by
  rw [hπ, hs, hπ]
  obtain ⟨l,u,t,e⟩ := chart_surj (T M.D i) z
  rw [← e, chart_map, chart_map, chart_map, ho]

include hπ hq in
lemma joint_injective (i : ℕ) :
    Function.Injective (fun z : RealRow v i => fun a => π i a z) := by
  induction i with
  | zero => exact fun _ _ _ => (zero_row_single M.D q hq).elim _ _
  | succ i ih =>
    intro u w h
    obtain ⟨t,e,ht,he⟩ := realized_split M.D q hq i
    have hq' (a : Fin (i+1)) :
        SSet.toTop.map (q (i+1) a) u = SSet.toTop.map (q (i+1) a) w := by
      apply M.h.injective
      rw [← hπ, ← hπ]
      exact congrFun h a
    apply (TopCat.homeoOfIso e).injective
    change e.hom u = e.hom w
    rw [he,he]
    refine Prod.ext (hq' 0) (ih ?_)
    funext a
    change π i a (SSet.toTop.map t u) = π i a (SSet.toTop.map t w)
    rw [hπ,hπ,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,ht,hq']

include hπ hq in
lemma based_split (i : ℕ) :
    ∃ (t : BasedMap (RealRow v (i+1)) (RealRow v i))
      (e : R (T M.D (i+1)) ≅ compactlyGeneratedProduct (R (Bar.underlying M.D)) (R (T M.D i))),
      (∀ a : Fin i, (π i a).comp t = π (i+1) a.succ) ∧
      ∀ z, e.hom z = (M.h.symm (π (i+1) 0 z), t z) := by
  obtain ⟨t,e,ht,he⟩ := realized_split M.D q hq i
  have hp (a : Fin i) (z : RealRow v (i+1)) :
      π i a (SSet.toTop.map t z) = π (i+1) a.succ z := by
    rw [hπ,hπ,← ConcreteCategory.comp_apply,← Functor.map_comp,ht]
  have pt' : SSet.toTop.map t (RealRow v (i+1)).point = (RealRow v i).point := by
    apply joint_injective M v q π hπ hq i
    funext a
    exact (hp a _).trans ((π (i+1) a.succ).point_eq.trans (π i a).point_eq.symm)
  refine ⟨⟨(SSet.toTop.map t).hom,pt'⟩,e,fun a => BasedMap.ext (hp a),?_⟩
  intro z
  rw [he,hπ,M.h.symm_apply_apply]
  rfl


variable (t : ∀ i, BasedMap (RealRow v (i+1)) (RealRow v i))
    (ht : ∀ i (a : Fin i), (π i a).comp (t i) = π (i+1) a.succ)

include hπ hs hq ho ht in
lemma tail_zero (i : ℕ) : (t i).comp (s i 0) = BasedMap.id _ := by
  apply BasedMap.ext
  intro z
  apply joint_injective M v q π hπ hq i
  funext a
  change π i a (t i (s i 0 z)) = π i a z
  exact (congrArg (fun g : BasedMap _ _ => g (s i 0 z)) (ht i a)).trans
    (projection_other M v q π s hπ hs ho i 0 a z)

include hπ hs hq ho hz ht in
lemma tail_insert (i : ℕ) (r : Fin (i+1)) :
    (t (i+1)).comp (s (i+1) r.succ) = (s i r).comp (t i) := by
  apply BasedMap.ext
  intro z
  apply joint_injective M v q π hπ hq (i+1)
  funext a
  change π (i+1) a (t (i+1) (s (i+1) r.succ z)) = π (i+1) a (s i r (t i z))
  refine (congrArg (fun g : BasedMap _ _ => g (s (i+1) r.succ z)) (ht (i+1) a)).trans ?_
  by_cases h : a = r
  · subst a
    exact (projection_insert M v q π s hπ hs hz (i+1) r.succ z).trans
      (projection_insert M v q π s hπ hs hz i r (t i z)).symm
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    rw [← Fin.succ_succAbove_succ, projection_other M v q π s hπ hs ho,
      projection_other M v q π s hπ hs ho]
    exact congrArg (fun g : BasedMap _ _ => g z) (ht i k).symm

include hπ hs ho in
lemma head_insert (i : ℕ) (r : Fin (i+1)) :
    (π (i+2) 0).comp (s (i+1) r.succ) = π (i+1) 0 := by
  apply BasedMap.ext
  intro z
  have e := projection_other M v q π s hπ hs ho (i+1) r.succ 0 z
  rw [Fin.succ_succAbove_zero] at e
  exact e

end Rows

open P202Specs.AlexanderWhitney (Diagonal)
open private cup_pull pull_grade from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation

/-- Split a total degree between the first monomial and its tail. -/
abbrev First (p n j : ℕ) := Σ d : Diagonal j, Monomial p n d.val.1

abbrev rest (u : First p n j) := u.1.val.2

lemma first_finite (hp : Nat.Prime p) (ho : Odd p) (hn : 0 < n) (j : ℕ) :
    Finite (First p n j) := by
  let : ∀ d : Diagonal j, Finite (Monomial p n d.val.1) :=
    fun d => finite_monomials hp ho hn _
  unfold First
  infer_instance

abbrev WordsWithHead (p n i j : ℕ) := Σ u : First p n j, Basis p n i (rest u)

def consEquiv : WordsWithHead p n i j ≃ Basis p n (i+1) j where
  toFun w := ⟨⟨w.1.1.val.1,w.1.2⟩ :: w.2.val, by
    rw [List.length_cons, w.2.property.1], by
    rw [List.map_cons,List.sum_cons,w.2.property.2]
    exact w.1.1.property⟩
  invFun w := by
    obtain ⟨l,h,e⟩ := w
    cases l with
    | nil => simp at h
    | cons a l =>
      exact ⟨⟨⟨(a.1,(l.map Sigma.fst).sum),e⟩,a.2⟩,⟨l,Nat.succ.inj h,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟨d,k⟩,e⟩,m⟩,⟨l,h,g⟩⟩
    change (l.map Sigma.fst).sum = k at g
    subst k
    rfl
  right_inv := by
    rintro ⟨l,h,g⟩
    cases l with
    | nil => simp at h
    | cons a l => rfl

abbrev Coeff (p n j : ℕ) (Y : BasedSpace.{0}) :=
  ∀ u : First p n j, H Y (ZMod p) (rest u)

def term (b : Cups p (pt X)) (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (u : First p n j) (z : H Y (ZMod p) (rest u)) : H X (ZMod p) j :=
  regrade u.1.property (b _ _ (pullH f (ZMod p) _ (monomialValue c A x u.2))
    (pullH t (ZMod p) _ z))

def expand [Fintype (First p n j)] (b : Cups p (pt X))
    (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (z : Coeff p n j Y) : H X (ZMod p) j :=
  ∑ u, term c A x b f t u (z u)

lemma term_zero (b : Cups p (pt X)) (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (u : First p n j) : term c A x b f t u 0 = 0 := by
  rw [term,map_zero,map_zero,grade_zero]

lemma expand_zero [Fintype (First p n j)] (b : Cups p (pt X))
    (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y) :
    expand (j := j) c A x b f t 0 = 0 := by
  simp only [expand,Pi.zero_apply,term_zero,Finset.sum_const_zero]

lemma cons_value (b : Cups p (pt X)) (b' : Cups p (pt Y)) (hb : IsCup b) (hb' : IsCup b')
    (π : Fin (i+2) → BasedMap X (K (ZMod p) n))
    (ρ : Fin (i+1) → BasedMap Y (K (ZMod p) n))
    (t : BasedMap X Y) (ht : ∀ a, (ρ a).comp t = π a.succ)
    (u : First p n j) (w : Basis p n (i+1) (rest u)) :
    value c A x b π (consEquiv ⟨u,w⟩) =
      term c A x b (π 0) t u (value c A x b' ρ w) := by
  rw [term, value_natural c A x b' ρ b hb' hb]
  simp_rw [ht]
  obtain ⟨⟨⟨d,k⟩,e⟩,m⟩ := u
  obtain ⟨l,h,g⟩ := w
  change (l.map Sigma.fst).sum = k at g
  subst k
  cases l with
  | nil => simp at h
  | cons a l =>
    change l.length.succ = i.succ at h
    have he := Nat.succ.inj h
    subst i
    change regrade e (slots c A x b (⟨d,m⟩ :: a :: l) π) = _
    rw [slots]
    rfl

lemma term_sum (b : Cups p (pt X)) (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (u : First p n j) (b' : Cups p (pt Y)) (ρ : Fin i → BasedMap Y (K (ZMod p) n))
    (w : V p n i (rest u)) :
    term c A x b f t u (eval c A x b' ρ w) =
      w.sum (fun a r => r.val • term c A x b f t u (value c A x b' ρ a)) := by
  obtain ⟨⟨⟨d,k⟩,e⟩,m⟩ := u
  change d + k = j at e
  subst j
  simp only [term,eval,regrade,Finsupp.sum,map_sum,map_nsmul]

lemma expand_pull {X' Y' : BasedSpace.{0}} [Fintype (First p n j)]
    (b : Cups p (pt X)) (b' : Cups p (pt X')) (hb : IsCup b) (hb' : IsCup b')
    (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (f' : BasedMap X' (K (ZMod p) n)) (t' : BasedMap X' Y')
    (g : BasedMap X' X) (k : BasedMap Y' Y)
    (hf : f.comp g = f') (ht : t.comp g = k.comp t') (z : Coeff p n j Y) :
    pullH g (ZMod p) j (expand c A x b f t z) =
      expand c A x b' f' t' (fun u => pullH k (ZMod p) _ (z u)) := by
  rw [expand,map_sum,expand]
  apply Finset.sum_congr rfl
  intro u _
  rw [term,term,pull_grade,cup_pull b b' hb hb',← EMNormalization.pull_comp,
    ← EMNormalization.pull_comp,hf,ht,EMNormalization.pull_comp]

abbrev TailVectors (p n i j : ℕ) :=
  ∀ u : First p n j, V p n i (rest u)

def joinVectors [Fintype (First p n j)] : TailVectors p n i j ≃ V p n (i+1) j :=
  Finsupp.sigmaFinsuppEquivPiFinsupp.symm.trans
    (Finsupp.domCongr consEquiv).toEquiv

lemma eval_join [Fintype (First p n j)] (b : Cups p (pt X)) (b' : Cups p (pt Y))
    (hb : IsCup b) (hb' : IsCup b')
    (π : Fin (i+2) → BasedMap X (K (ZMod p) n))
    (ρ : Fin (i+1) → BasedMap Y (K (ZMod p) n))
    (t : BasedMap X Y) (ht : ∀ a, (ρ a).comp t = π a.succ)
    (w : TailVectors p n (i+1) j) :
    eval c A x b π (joinVectors w) =
      expand c A x b (π 0) t (fun u => eval c A x b' ρ (w u)) := by
  obtain ⟨a,rfl⟩ := Finsupp.sigmaFinsuppEquivPiFinsupp.surjective w
  have e : joinVectors (Finsupp.sigmaFinsuppEquivPiFinsupp a) =
      Finsupp.equivMapDomain consEquiv a := by
    unfold joinVectors
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [e,eval,Finsupp.sum_equivMapDomain,Finsupp.sigma_sum,expand]
  refine Eq.trans (Finset.sum_congr rfl (g := fun u =>
    term c A x b (π 0) t u (eval c A x b' ρ (a.split u))) ?_) ?_
  · intro u _
    rw [term_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only
    rw [cons_value c A x b b' hb hb' π ρ t ht]
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hz : a.split u = 0 := by
      by_contra hn
      exact hu ((Finsupp.mem_splitSupport_iff_nonzero a u).mpr hn)
    rw [hz,eval_zero,term_zero]

/-- Properties of the binary external product needed for removing the first slot. -/
def Mixed [Fintype (First p n j)] (b : Cups p (pt X))
    (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y) : Prop :=
  Function.Injective (expand (j := j) c A x b f t) ∧
    ∀ y : H X (ZMod p) j,
      (∀ (Z : BasedSpace.{0}) (g : BasedMap Z X),
        ((∀ z, f (g z) = (K (ZMod p) n).point) ∨ (∀ z, t (g z) = Y.point)) →
        pullH g (ZMod p) j y = 0) →
      ∃ z, expand c A x b f t z = y

section Induction
variable (M : Bar.Model (ZMod p) n)
    (v : ∀ i, (T M.D i).obj (op ⦋0⦌))
    (q : ∀ i, Fin i → (T M.D i ⟶ Bar.underlying M.D))
    (π : ∀ i, Fin i → BasedMap (RealRow v i) (K (ZMod p) n))
    (s : ∀ i, Fin (i+1) → BasedMap (RealRow v i) (RealRow v (i+1)))
    (hπ : ∀ i r z, π i r z = M.h (SSet.toTop.map (q i r) z))
    (hs : ∀ i r z, s i r z = SSet.toTop.map (insertMap M.D r) z)
    (hq : ∀ i l, Function.Bijective (fun z : (T M.D i).obj l =>
      fun r => (show M.D.obj l from (q i r).app l z)))
    (hz : ∀ i (r : Fin (i+1)) l z,
      (show M.D.obj l from (q (i+1) r).app l ((insertMap M.D r).app l z)) = 0)
    (b : ∀ i, Cups p (pt (RealRow v i))) (hb : ∀ i, IsCup (b i))
variable (ho : ∀ i (r : Fin (i+1)) l z (a : Fin i),
    (q (i+1) (r.succAbove a)).app l ((insertMap M.D r).app l z) = (q i a).app l z)
variable (t : ∀ i, BasedMap (RealRow v (i+1)) (RealRow v i))
    (ht : ∀ i (a : Fin i), (π i a).comp (t i) = π (i+1) a.succ)

include hπ hq in
lemma split_ext (i : ℕ) (u w : RealRow v (i+1))
    (hf : π (i+1) 0 u = π (i+1) 0 w) (hg : t i u = t i w)
    (hh : ∀ a, (π i a).comp (t i) = π (i+1) a.succ) : u = w := by
  apply joint_injective M v q π hπ hq (i+1)
  funext a
  refine Fin.cases hf (fun k => ?_) a
  change π (i+1) k.succ u = π (i+1) k.succ w
  rw [← hh]
  exact congrArg (π i k) hg

include hπ hs hq hz ho ht in
lemma head_section (i : ℕ) :
    ∃ g : BasedMap (K (ZMod p) n) (RealRow v (i+1)),
      (∀ z, π (i+1) 0 (g z) = z) ∧ ∀ z, t i (g z) = (RealRow v i).point := by
  induction i with
  | zero =>
    have hi : IsIso (q 1 0) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro l
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro z w h
        apply (hq 1 l).1
        funext r
        rw [Fin.eq_zero r]
        exact h
      · intro y
        obtain ⟨z,e⟩ := (hq 1 l).2 (fun _ => y)
        exact ⟨z,congrFun e 0⟩
    let e : RealRow v 1 ≃ₜ K (ZMod p) n :=
      (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (q 1 0)))).trans M.h
    have he (z) : π 1 0 z = e z := hπ 1 0 z
    refine ⟨⟨⟨e.symm,e.symm.continuous⟩,?_⟩,fun z => (he _).trans (e.apply_symm_apply z),
      fun z => (zero_row_single M.D q hq).elim _ _⟩
    change e.symm (K (ZMod p) n).point = _
    rw [← (π 1 0).point_eq,he,e.symm_apply_apply]
  | succ i ih =>
    obtain ⟨g,hg,h0⟩ := ih
    refine ⟨(s (i+1) (Fin.succ 0)).comp g,?_,?_⟩
    · intro z
      exact (congrArg (fun f : BasedMap _ _ => f (g z))
        (head_insert M v q π s hπ hs ho i 0)).trans (hg z)
    · intro z
      refine (congrArg (fun f : BasedMap _ _ => f (g z))
        (tail_insert M v q π s hπ hs hq hz ho t ht i 0)).trans ?_
      change s i 0 (t i (g z)) = _
      rw [h0,BasedMap.point_eq]

include hπ hs hq hz ho ht in
lemma vanishes_axes (i : ℕ) (y : H (RealRow v (i+2)) (ZMod p) j)
    (hy : InsertionKernel s (i+2) y) (Z : BasedSpace.{0}) (g : BasedMap Z (RealRow v (i+2)))
    (h : (∀ z, π (i+2) 0 (g z) = (K (ZMod p) n).point) ∨
      (∀ z, t (i+1) (g z) = (RealRow v (i+1)).point)) :
    pullH g (ZMod p) j y = 0 := by
  have fac : ∃ r k, g = (s (i+1) r).comp k := by
    rcases h with h|h
    · refine ⟨0,(t (i+1)).comp g,BasedMap.ext fun z => ?_⟩
      apply split_ext M v q π hπ hq t (i+1) _ _ _ _ (ht _)
      · exact (h z).trans (projection_insert M v q π s hπ hs hz _ 0 (t (i+1) (g z))).symm
      · exact (congrArg (fun f : BasedMap _ _ => f (t (i+1) (g z)))
          (tail_zero M v q π s hπ hs hq ho t ht (i+1))).symm
    · obtain ⟨a,ha,h0⟩ := head_section M v q π s hπ hs hq hz ho t ht i
      let k := a.comp ((π (i+2) 0).comp g)
      refine ⟨Fin.succ 0,k,BasedMap.ext fun z => ?_⟩
      refine split_ext M v q π hπ hq t (i+1) _ _ ?_ ?_ (ht _)
      · exact (ha _).symm.trans (congrArg (fun f : BasedMap _ _ => f (k z))
          (head_insert M v q π s hπ hs ho i 0)).symm
      · symm
        refine (congrArg (fun f : BasedMap _ _ => f (k z))
          (tail_insert M v q π s hπ hs hq hz ho t ht i 0)).trans ?_
        change s i 0 (t i (a (π (i+2) 0 (g z)))) = _
        rw [h0, BasedMap.point_eq,h]
  obtain ⟨r,k,rfl⟩ := fac
  rw [EMNormalization.pull_comp, hy r,map_zero]

variable [∀ d : ℕ, Fintype (First p n d)]
variable (mix : ∀ i j : ℕ, Mixed (j := j) c A x (b (i+1)) (π (i+1) 0) (t i))

include hπ hs hq hz ho ht hb mix in
lemma tail_normalized (i : ℕ) (z : Coeff p n j (RealRow v (i+1)))
    (hy : InsertionKernel s (i+2) (expand c A x (b (i+2)) (π (i+2) 0) (t (i+1)) z)) :
    ∀ u, InsertionKernel s (i+1) (z u) := by
  intro u r
  have eq := expand_pull c A x _ _ (hb (i+2)) (hb (i+1)) _ _ _ _ (s (i+1) r.succ)
    (s i r) (head_insert M v q π s hπ hs ho i r)
    (tail_insert M v q π s hπ hs hq hz ho t ht i r) z
  have h : (fun a => pullH (s i r) (ZMod p) (rest a) (z a)) = (0 : Coeff p n j (RealRow v i)) :=
    (mix i j).1 (eq.symm.trans ((hy r.succ).trans (expand_zero c A x _ _ _).symm))
  exact congrFun h u

include hπ hs hq hz ho ht hb mix in
lemma positive_rows (h : ∀ d, BasisAt (monomialValue (d := d) c A x))
    (i j : ℕ) :
    Function.Injective (eval (j := j) c A x (b (i+1)) (π (i+1))) ∧
    ∀ y : H (RealRow v (i+1)) (ZMod p) j, InsertionKernel s (i+1) y →
      ∃ w, eval c A x (b (i+1)) (π (i+1)) w = y := by
  induction i generalizing j with
  | zero =>
    have bij := basis_one c A x (b 1) (π 1) (h j) (one_projection M v q π hπ hq j)
    exact ⟨bij.1,fun y _ => bij.2 y⟩
  | succ i ih =>
    have he := eval_join (j := j) c A x _ _ (hb (i+2)) (hb (i+1)) (π (i+2)) (π (i+1))
      (t (i+1)) (ht (i+1))
    constructor
    · intro a a' ha
      obtain ⟨w,rfl⟩ := (joinVectors (p := p) (n := n) (i := i+1) (j := j)).surjective a
      obtain ⟨w',rfl⟩ := (joinVectors (p := p) (n := n) (i := i+1) (j := j)).surjective a'
      rw [he,he] at ha
      have eq := (mix (i+1) j).1 ha
      apply congrArg
      funext u
      exact (ih (rest u)).1 (congrFun eq u)
    · intro y hy
      obtain ⟨z,rfl⟩ := (mix (i+1) j).2 y
        (vanishes_axes M v q π s hπ hs hq hz ho t ht i y hy)
      have hz' := tail_normalized c A x M v q π s hπ hs hq hz b hb ho t ht mix i z hy
      choose w hw using fun u => (ih (rest u)).2 (z u) (hz' u)
      refine ⟨joinVectors w,?_⟩
      rw [he,show (fun u => eval c A x (b (i+1)) (π (i+1)) (w u)) = z from funext hw]

include hπ hs hq hz ho ht hb mix in
lemma basis_of_mixed (h : ∀ d, BasisAt (monomialValue (d := d) c A x))
    (hj : 0 < j) (i : ℕ) :
    Function.Injective (eval (j := j) c A x (b i) (π i)) ∧
    ∀ y : H (RealRow v i) (ZMod p) j, InsertionKernel s i y ↔
      ∃ w, eval c A x (b i) (π i) w = y := by
  cases i with
  | zero => exact basis_small c A x M v q π s hπ hs hq hz b hb h hj (by decide)
  | succ i =>
    obtain ⟨inj,onto⟩ := positive_rows c A x M v q π s hπ hs hq hz b hb ho t ht mix h i j
    refine ⟨inj,fun y => ⟨onto y,?_⟩⟩
    rintro ⟨w,rfl⟩
    exact image_subset c A x M v q π s hπ hs hz b hb w

end Induction

open scoped TensorProduct
open P202Specs.RelativeCupProduct (HR)
open Top03Specs.RelativeCohomologyKunneth (CohomologySum CohomologySummand)

lemma tensor_coordinates {k U W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {ι : Type} [Fintype ι] (v : ι → U)
    (hv : Function.Bijective (Finsupp.linearCombination k v)) :
    Function.Bijective (fun w : ι → W => ∑ a, v a ⊗ₜ[k] w a) := by
  classical
  let e := (Finsupp.linearEquivFunOnFinite k k ι).symm.trans
    (LinearEquiv.ofBijective _ hv)
  let g := ((TensorProduct.piScalarRight k k W ι).symm.trans
    (TensorProduct.comm k W (ι → k))).trans (TensorProduct.congr e (LinearEquiv.refl k W))
  have eq (w : ι → W) : ∑ a, v a ⊗ₜ[k] w a = g w := by
    have h : (∑ a, Pi.single a (w a)) = w := by
      funext a
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← h,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [g,e]
  rw [show (fun w : ι → W => ∑ a, v a ⊗ₜ[k] w a) = g from funext eq]
  exact g.bijective

lemma direct_coordinates {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :
    Function.Bijective (fun v : ∀ i, V i => ∑ i, DirectSum.lof k ι V i (v i)) := by
  let e := DirectSum.linearEquivFunOnFintype k ι V
  have eq (v : ∀ i, V i) : ∑ i, DirectSum.lof k ι V i (v i) = e.symm v := by
    apply e.injective
    rw [e.apply_symm_apply,map_sum]
    funext i
    simp [e,Finset.sum_apply]
  rw [show (fun v : ∀ i, V i => ∑ i, DirectSum.lof k ι V i (v i)) = e.symm from funext eq]
  exact e.symm.bijective

section Field
variable [Fact (Nat.Prime p)]
variable (e : ProductTheorems.CohComparison.{0,0} (ZMod p))

lemma field_basis (h : BasisAt (monomialValue (d := j) c A x)) :
    Function.Bijective (Finsupp.linearCombination (ZMod p)
      (fun m : Monomial p n j => e (space p n) j (monomialValue c A x m))) := by
  let f := fun a : Monomial p n j →₀ ZMod p =>
    a.sum fun m r => r.val • monomialValue c A x m
  have he : ⇑(Finsupp.linearCombination (ZMod p)
      (fun m : Monomial p n j => e (space p n) j (monomialValue c A x m))) =
      e (space p n) j ∘ f := by
    funext a
    simp only [Finsupp.linearCombination_apply, Function.comp_apply, f, Finsupp.sum,map_sum,map_nsmul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  rw [he]
  exact (e (space p n) j).bijective.comp h.2


abbrev Graded (p n : ℕ) [Fact (Nat.Prime p)] (Y : BasedSpace.{0}) (j : ℕ) :=
  CohomologySum (ZMod p) (space p n) (pt Y) j

def pureTerm (u : First p n j) (y : H Y (ZMod p) (rest u)) : Graded p n Y j :=
  DirectSum.lof (ZMod p) _ _ u.1
    (e (space p n) _ (monomialValue c A x u.2) ⊗ₜ[ZMod p] e (pt Y) _ y)

def toGraded [Fintype (First p n j)] (z : Coeff p n j Y) : Graded p n Y j :=
  ∑ u, pureTerm c A x e u (z u)

lemma pi_bij {ι : Type} {U V : ι → Type} (g : ∀ a, U a → V a)
    (hg : ∀ a, Function.Bijective (g a)) :
    Function.Bijective (fun w : ∀ a, U a => fun a => g a (w a)) := by
  constructor
  · intro u w h
    exact funext fun a => (hg a).1 (congrFun h a)
  · intro w
    choose u hu using fun a => (hg a).2 (w a)
    exact ⟨u,funext hu⟩

lemma toGraded_bijective [F : Fintype (First p n j)]
    (fin : ∀ d, Finite (Monomial p n d))
    (h : ∀ d, BasisAt (monomialValue (d := d) c A x)) :
    Function.Bijective (toGraded (Y := Y) (j := j) c A x e) := by
  classical
  let : ∀ d, Fintype (Monomial p n d) := fun d => Fintype.ofFinite _
  have ef : F = (Sigma.instFintype : Fintype (First p n j)) :=
    Subsingleton.elim _ _
  subst F
  let U := fun d : Diagonal j => Monomial p n d.val.1 → H Y (ZMod p) d.val.2
  let W := fun d : Diagonal j =>
    CohomologySummand (ZMod p) (space p n) (pt Y) d.val
  let split : Coeff p n j Y → ∀ d, U d := fun z d m => z ⟨d,m⟩
  have hs : Function.Bijective split := by
    constructor
    · intro z w eq
      funext ⟨d,m⟩
      exact congrFun (congrFun eq d) m
    · intro z
      exact ⟨fun u => z u.1 u.2,rfl⟩
  let g : ∀ d, U d → W d := fun d w => ∑ m,
    e (space p n) d.val.1 (monomialValue c A x m) ⊗ₜ[ZMod p] e (pt Y) d.val.2 (w m)
  have hg (d) : Function.Bijective (g d) := by
    exact (tensor_coordinates (W := HR (ZMod p) (pt Y) d.val.2) _
      (field_basis c A x e (h d.val.1))).comp
        (pi_bij (U := fun _ : Monomial p n d.val.1 => H Y (ZMod p) d.val.2)
          (V := fun _ => HR (ZMod p) (pt Y) d.val.2)
          (fun _ => e (pt Y) d.val.2) (fun _ => (e (pt Y) d.val.2).bijective))
  have eq : toGraded (Y := Y) (j := j) c A x e =
      fun z => ∑ d, DirectSum.lof (ZMod p) _ W d (g d (split z d)) := by
    funext z
    unfold toGraded
    rw [Fintype.sum_sigma]
    simp only [g,map_sum]
    rfl
  rw [eq]
  exact (direct_coordinates (k := ZMod p) W).comp ((pi_bij g hg).comp hs)

end Field

section Binary
variable [Fact (Nat.Prime p)]
variable (e : ProductTheorems.CohComparison.{0,0} (ZMod p))

/-- The binary comparison takes a direct sum of relative field tensor products
to the mixed summand. Its pure tensor formula uses the given cup operation. -/
def Binary (b : Cups p (pt X)) (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (j : ℕ) : Prop :=
  ∃ L : Graded p n Y j →+ H X (ZMod p) j, Function.Injective L ∧
    (∀ y : H X (ZMod p) j,
      (∀ (Z : BasedSpace.{0}) (g : BasedMap Z X),
        ((∀ z, f (g z) = (K (ZMod p) n).point) ∨ (∀ z, t (g z) = Y.point)) →
        pullH g (ZMod p) j y = 0) → ∃ w, L w = y) ∧
    ∀ (d k : ℕ) (h : d+k=j) (a : Group p n d) (z : H Y (ZMod p) k),
      L (DirectSum.lof (ZMod p) _ _ (⟨(d,k),h⟩ : Diagonal j)
        (e (space p n) d a ⊗ₜ[ZMod p] e (pt Y) k z)) =
      regrade h (b d k (pullH f (ZMod p) d a) (pullH t (ZMod p) k z))

lemma mixed_of_binary [Fintype (First p n j)]
    (fin : ∀ d, Finite (Monomial p n d)) (h : ∀ d, BasisAt (monomialValue (d := d) c A x))
    (b : Cups p (pt X)) (f : BasedMap X (K (ZMod p) n)) (t : BasedMap X Y)
    (hb : Binary e b f t j) : Mixed (j := j) c A x b f t := by
  obtain ⟨L,inj,onto,hpure⟩ := hb
  have he : expand (j := j) c A x b f t = L ∘ toGraded c A x e := by
    funext z
    rw [Function.comp_apply,toGraded,map_sum,expand]
    apply Finset.sum_congr rfl
    intro u _
    exact (hpure _ _ u.1.property (monomialValue c A x u.2) (z u)).symm
  have bij := toGraded_bijective (j := j) (Y := Y) c A x e fin h
  unfold Mixed
  rw [he]
  refine ⟨inj.comp bij.1,?_⟩
  intro y hy
  obtain ⟨w,rfl⟩ := onto y hy
  obtain ⟨z,rfl⟩ := bij.2 w
  exact ⟨z,rfl⟩

end Binary

open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma row_cells {D : Bar.Simp} (v : ∀ i, (T D i).obj (op ⦋0⦌)) (i : ℕ) :
    Nonempty (Spaces.basedCells (RealRow v i)) := by
  let U := JointGeometry.EMSpaces.basedRealization (X := T D i) (v i)
  let := U.hausdorff
  exact EMLetters.cells_of_vertex U.toBasedSpace ⟨U.cells,U.pointCell⟩

/-- Testing on compact Hausdorff domains avoids replacing the realized
product by an ordinary product homeomorphism. -/
def ProductChart {U : BasedSpace.{0}} (f : BasedMap X U) (t : BasedMap X Y) : Prop :=
  Function.Injective (fun z => (f z,t z)) ∧
  ∀ (S : CompHaus.{0}) (g : C(S,U × Y)), ∃ l : C(S,X), ∀ z, (f (l z),t (l z)) = g z

lemma chart_of_split (M : Bar.Model (ZMod p) n)
    (v : ∀ i, (T M.D i).obj (op ⦋0⦌))
    (f : BasedMap (RealRow v (i+1)) (K (ZMod p) n))
    (t : BasedMap (RealRow v (i+1)) (RealRow v i))
    (e : R (T M.D (i+1)) ≅ compactlyGeneratedProduct (R (Bar.underlying M.D)) (R (T M.D i)))
    (he : ∀ z, e.hom z = (M.h.symm (f z), t z)) : ProductChart f t := by
  constructor
  · intro z w h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply (TopCat.homeoOfIso e).injective
    change e.hom z = e.hom w
    rw [he,he,a,b]
  · intro S g
    let l : S → compactlyGeneratedProduct (R (Bar.underlying M.D)) (R (T M.D i)) :=
      fun z => (M.h.symm (g z).1, (g z).2)
    have hl : Continuous l := by
      exact @continuous_to_kification (R (Bar.underlying M.D) × R (T M.D i))
        instTopologicalSpaceProd S ⟨l, (M.h.symm.continuous.comp g.continuous.fst).prodMk g.continuous.snd⟩
    refine ⟨⟨fun z => e.inv (l z),e.inv.hom.continuous.comp hl⟩,?_⟩
    intro z
    have h := (he (e.inv (l z))).symm.trans (Iso.inv_hom_id_apply e (l z))
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    exact Prod.ext (M.h.symm.injective ha) hb

namespace Axis
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open OrdinarySpec
open P202Specs.RelativeSingularChains (Pair inclusion projection projection_map)
open P202Specs.RelativeCupProduct (TwoSubspaces sumInclusion sumProjection sumQuotient)
open Top03.Products.Expected (productSubspaces)
open ProductsReducedKunneth (axes)
variable {U X Y : BasedSpace.{0}} (f : BasedMap X U) (t : BasedMap X Y)

def pair : X.space ⟶ (axes U Y).space :=
  TopCat.ofHom ⟨fun z => (f z,t z), f.hom.continuous.prodMk t.hom.continuous⟩

abbrev proj (X : BasedSpace.{0}) := projection sing (pt X)
abbrev out (U Y : BasedSpace.{0}) := sumProjection ℤ (axes U Y)

lemma kill_left {Z : TopCat.{0}} (g : Z ⟶ (axes U Y).space)
    (hg : ∀ z, (g z).1 = U.point) : sing.map g ≫ out U Y = 0 := by
  let D := axes U Y
  let a : Z ⟶ D.leftPair.sub := TopCat.ofHom ⟨fun z => ⟨g z,hg z⟩,g.hom.continuous.subtype_mk _⟩
  have h := congrArg (fun m => biprod.inl ≫ m) (cokernel.condition (sumInclusion ℤ D))
  simp only [sumInclusion,biprod.inl_desc_assoc,comp_zero] at h
  change sing.map (a ≫ D.leftPair.inclusion) ≫ _ = _
  rw [Functor.map_comp,Category.assoc,show sing.map D.leftPair.inclusion ≫ out U Y = 0 from h,
    comp_zero]

lemma kill_right {Z : TopCat.{0}} (g : Z ⟶ (axes U Y).space)
    (hg : ∀ z, (g z).2 = Y.point) : sing.map g ≫ out U Y = 0 := by
  let D := axes U Y
  let a : Z ⟶ D.rightPair.sub := TopCat.ofHom ⟨fun z => ⟨g z,hg z⟩,g.hom.continuous.subtype_mk _⟩
  have h := congrArg (fun m => biprod.inr ≫ m) (cokernel.condition (sumInclusion ℤ D))
  simp only [sumInclusion,biprod.inr_desc_assoc,comp_zero] at h
  change sing.map (a ≫ D.rightPair.inclusion) ≫ _ = _
  rw [Functor.map_comp,Category.assoc,show sing.map D.rightPair.inclusion ≫ out U Y = 0 from h,
    comp_zero]

def quotient : red X ⟶ sumQuotient ℤ (axes U Y) :=
  cokernel.desc (inclusion sing (pt X)) (sing.map (pair f t) ≫ out U Y) (by
    change sing.map (pt X).inclusion ≫ sing.map _ ≫ _ = _
    rw [← Category.assoc,← Functor.map_comp]
    apply kill_left
    intro z
    change f z.val = _
    rw [show z.val = X.point from z.property,f.point_eq])

lemma quotient_eq : proj X ≫ quotient f t = sing.map (pair f t) ≫ out U Y :=
  cokernel.π_desc _ _ _

structure Sections where
  a : BasedMap U X
  b : BasedMap Y X
  fa : ∀ z, f (a z) = z
  fb : ∀ z, f (b z) = U.point
  ta : ∀ z, t (a z) = Y.point
  tb : ∀ z, t (b z) = z

variable (s : Sections f t)
abbrev L := s.b.comp t
abbrev R := s.a.comp f
abbrev endo (a : BasedMap X X) := (pointed a).map
lemma push_eq (a : BasedMap X X) : proj X ≫ push a = sing.map (endo a) ≫ proj X :=
  projection_map sing (pointed a)

lemma kill_L : push (L f t s) ≫ quotient f t = 0 := by
  apply (cancel_epi (proj X)).mp
  rw [← Category.assoc,push_eq,Category.assoc,quotient_eq,← Category.assoc,← Functor.map_comp,comp_zero]
  exact kill_left _ (fun z => s.fb (t z))

lemma kill_R : push (R f t s) ≫ quotient f t = 0 := by
  apply (cancel_epi (proj X)).mp
  rw [← Category.assoc,push_eq,Category.assoc,quotient_eq,← Category.assoc,← Functor.map_comp,comp_zero]
  exact kill_right _ (fun z => s.ta (f z))

lemma commute : push (L f t s) ≫ push (R f t s) = push (R f t s) ≫ push (L f t s) := by
  rw [Ordinary.push_comp,Ordinary.push_comp]
  have a : (R f t s).comp (L f t s) = BasedMap.const X X := by
    apply BasedMap.ext
    intro z
    change s.a (f (s.b (t z))) = X.point
    rw [s.fb,s.a.point_eq]
  have b : (L f t s).comp (R f t s) = BasedMap.const X X := by
    apply BasedMap.ext
    intro z
    change s.b (t (s.a (f z))) = X.point
    rw [s.ta,s.b.point_eq]
  rw [a,b]

lemma pair_iso (hc : ProductChart f t) : IsIso (sing.map (pair f t)) :=
  SmashComparison.singIso _ hc.1 hc.2

lemma retract_chain (hc : ProductChart f t) (s : Sections f t) :
    ∃ r : sumQuotient ℤ (axes U Y) ⟶ red X,
      r ≫ quotient f t = 𝟙 _ ∧ quotient f t ≫ r =
      (𝟙 _ - push (L f t s)) ≫ (𝟙 _ - push (R f t s)) := by
  let := pair_iso f t hc
  let D := axes U Y
  let F := sing.map (pair f t)
  let E := (𝟙 _ - push (L f t s)) ≫ (𝟙 _ - push (R f t s))
  have rev : E = (𝟙 _ - push (R f t s)) ≫ (𝟙 _ - push (L f t s)) := by
    simp only [E,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      commute f t s]
    abel
  have aux {Z : TopCat.{0}} (g : Z ⟶ D.space) (l : Z ⟶ X.space)
      (a : BasedMap X X) (b : red X ⟶ red X)
      (h : l ≫ pair f t = g) (hl : l ≫ endo a = l)
      (he : E = (𝟙 _ - push a) ≫ b) : sing.map g ≫ inv F ≫ proj X ≫ E = 0 := by
    rw [← h,Functor.map_comp]
    change (sing.map l ≫ F) ≫ inv F ≫ _ ≫ _ = _
    rw [Category.assoc,IsIso.hom_inv_id_assoc,he,← Category.assoc,← Category.assoc,
      Preadditive.comp_sub,Category.comp_id,Category.assoc,push_eq,← Category.assoc,
      ← Functor.map_comp,hl,sub_self,zero_comp]
  have kill : sumInclusion ℤ D ≫ inv F ≫ proj X ≫ E = 0 := by
    apply biprod.hom_ext'
    · rw [sumInclusion,biprod.inl_desc_assoc,comp_zero]
      let l : D.leftPair.sub ⟶ X.space := TopCat.ofHom ⟨fun z => s.b z.val.2,
        s.b.hom.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
      refine aux _ l (L f t s) (𝟙 _ - push (R f t s)) ?_ ?_ rfl
      · apply TopCat.ext
        intro z
        exact Prod.ext ((s.fb _).trans (Eq.symm z.property)) (s.tb _)
      · apply TopCat.ext
        intro z
        exact congrArg s.b (s.tb z.val.2)
    · rw [sumInclusion,biprod.inr_desc_assoc,comp_zero]
      let l : D.rightPair.sub ⟶ X.space := TopCat.ofHom ⟨fun z => s.a z.val.1,
        s.a.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
      refine aux _ l (R f t s) (𝟙 _ - push (L f t s)) ?_ ?_ rev
      · apply TopCat.ext
        intro z
        exact Prod.ext (s.fa _) ((s.ta _).trans (Eq.symm z.property))
      · apply TopCat.ext
        intro z
        exact congrArg s.a (s.fa z.val.1)
  let r := cokernel.desc _ _ kill
  have hr : out U Y ≫ r = inv F ≫ proj X ≫ E := cokernel.π_desc _ _ _
  have eq : quotient f t ≫ r = E := by
    apply (cancel_epi (proj X)).mp
    rw [← Category.assoc,quotient_eq,Category.assoc,hr]
    exact IsIso.hom_inv_id_assoc F _
  refine ⟨r,?_,eq⟩
  apply (cancel_epi (out U Y)).mp
  rw [← Category.assoc,hr,Category.assoc,Category.assoc]
  have e : E ≫ quotient f t = quotient f t := by
    simp only [E,Category.assoc,Preadditive.sub_comp,Category.id_comp,kill_R,kill_L,sub_zero]
  rw [e,quotient_eq,Category.comp_id]
  exact IsIso.inv_hom_id_assoc F _

variable {p j : ℕ}

abbrev coh (p j : ℕ) : Ch.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  contra.{0,0} (ZMod p) ⋙ homologyFunctor _ _ (j : ℤ)

abbrev axisPull (p j : ℕ) := ((coh p j).map (quotient f t).op).hom

lemma axis_inj (hc : ProductChart f t) (s : Sections f t) (p j : ℕ) :
    Function.Injective (axisPull f t p j) := by
  obtain ⟨r,hr,_⟩ := retract_chain f t hc s
  have h : (coh p j).map (quotient f t).op ≫ (coh p j).map r.op = 𝟙 _ := by
    rw [← Functor.map_comp,← op_comp,hr,op_id,CategoryTheory.Functor.map_id]
  exact (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac h)

lemma axis_image (hc : ProductChart f t) (s : Sections f t) (y : H X (ZMod p) j)
    (hy : ∀ (Z : BasedSpace.{0}) (g : BasedMap Z X),
      ((∀ z, f (g z) = U.point) ∨ (∀ z, t (g z) = Y.point)) →
      pullH g (ZMod p) j y = 0) :
    ∃ w, axisPull f t p j w = y := by
  obtain ⟨r,_,hr⟩ := retract_chain f t hc s
  let F := coh p j
  have hL : F.map (push (L f t s)).op y = 0 :=
    hy _ (L f t s) (.inl fun z => s.fb (t z))
  have hR : F.map (push (R f t s)).op y = 0 :=
    hy _ (R f t s) (.inr fun z => s.ta (f z))
  refine ⟨F.map r.op y,?_⟩
  change (F.map r.op ≫ F.map (quotient f t).op) y = _
  rw [← Functor.map_comp,← op_comp,hr,op_comp,Functor.map_comp]
  have ha (a : red X ⟶ red X) (h : F.map a.op y = 0) :
      F.map (𝟙 (red X) - a : red X ⟶ red X).op y = y := by
    rw [op_sub,op_id,Functor.map_sub,CategoryTheory.Functor.map_id]
    change (show F.obj (op (red X)) from y) - F.map a.op y = _
    rw [h,sub_zero]
  rw [ConcreteCategory.comp_apply,ha _ hR,ha _ hL]

open P202Specs.SingularChains (ordinaryNonnegativeIso chainMap)
def onCochains (p : ℕ) := (contra (ZMod p)).map (quotient f t).op

lemma value_pull (a : (SC (axes U Y) (ZMod p)).cycles (j : ℤ)) :
    rVal (pt X) (ZMod p) j (cyclesMap (onCochains f t p) (j : ℤ) a) =
      pull (pair f t) (sVal (axes U Y) (ZMod p) j a) := by
  have he := congrArg (fun k => k a) (cyclesMap_i (onCochains f t p) (j : ℤ))
  change (RC (pt X) (ZMod p)).iCycles (j : ℤ)
    (cyclesMap (onCochains f t p) (j : ℤ) a) =
    (onCochains f t p).f (j : ℤ) ((SC (axes U Y) (ZMod p)).iCycles _ a) at he
  change relVal _ _ j ((RC _ _).iCycles _ _) = _
  rw [he]
  apply LinearMap.ext
  intro z
  apply congrArg (show SumCo (axes U Y) j (ZMod p) from (SC (axes U Y) (ZMod p)).iCycles _ a)
  have h := congrArg (fun k => k.f (j : ℤ)) (quotient_eq f t)
  simp only [comp_f] at h
  change ((ordinaryNonnegativeIso ℤ ℤ X.space j).inv ≫
    (proj X).f (j : ℤ) ≫ (quotient f t).f (j : ℤ)) z =
    ((chainMap ℤ ℤ (pair f t)).f j ≫ (ordinaryNonnegativeIso ℤ ℤ (axes U Y).space j).inv ≫
      (out U Y).f (j : ℤ)) z
  rw [h,← Category.assoc]
  erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural,Category.assoc]

lemma cross_cup (b : Cups p (pt X)) (hb : IsCup b) (d k : ℕ)
    (μ : CrossOp (pt U) (pt Y) (ZMod p) (ZMod p) (ZMod p) d k)
    (hm : RepresentsCross (pt U) (pt Y) (LinearMap.mul ℤ (ZMod p)) d k μ)
    (u : H U (ZMod p) d) (w : H Y (ZMod p) k) :
    axisPull f t p (d+k) (toSum (axes U Y) (ZMod p) (d+k) (μ u w)) =
      b d k (pullH f (ZMod p) d u) (pullH t (ZMod p) k w) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt U) (ZMod p) d u
  obtain ⟨z,rfl⟩ := RelativeLaws.reps (pt Y) (ZMod p) k w
  obtain ⟨c,hc,ec⟩ := hm a z
  obtain ⟨l,hl,el⟩ := hb d k (cyclesMap (relPull (pointed f) _) (d : ℤ) a)
    (cyclesMap (relPull (pointed t) _) (k : ℤ) z)
  unfold pullH
  rw [ec,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,← el]
  have eq : axisPull f t p (d+k) (sClass (axes U Y) (ZMod p) (d+k) c) =
      rClass (pt X) (ZMod p) (d+k) (cyclesMap (onCochains f t p) ((d+k : ℕ) : ℤ) c) :=
    congrArg (fun g => g c) (homologyπ_naturality (onCochains f t p) ((d+k : ℕ) : ℤ))
  rw [eq]
  apply congrArg
  apply val_injective
  rw [value_pull,hc,hl,RelativeLaws.cross_cup,RelativeLaws.cup_pull,
    RelativeLaws.pull_comp,RelativeLaws.pull_comp,RelativeLaws.rVal_pull,RelativeLaws.rVal_pull]
  rfl

open ProductsReducedKunneth (pointCross point_bij pointedIso pointedCross)
open OrdinaryProducts (ringLaws openComparison crossClasses crossClassNatural)
open P202Specs.RelativeCupProduct (HR)
open P202Specs.AlexanderWhitney (Diagonal)
open scoped TensorProduct
section Field
variable [Fact (Nat.Prime p)] {n : ℕ}
variable (e : ScalarSpec.Comparison.{0,0} (ZMod p))
  (hc : ScalarSpec.Crosses (ZMod p) e)
  (hU : ReducedSpec.CW U) (hY : ReducedSpec.CW Y)

abbrev cmp : ProductTheorems.CohComparison.{0,0} (ZMod p) :=
  fun P d => (e.rel P).coh d

abbrev sumClass (j : ℕ) :=
  (toSum (axes U Y) (ZMod p) j).hom.toAddMonoidHom.comp
    (((e.rel (fat U Y)).coh j).symm.toAddMonoidHom.comp
      (pointCross (ZMod p) e U Y hU hY j).toAddMonoidHom)

lemma sumClass_bij (hfin : ProductTheorems.finiteCohomology (ZMod p) (pt U)) (j : ℕ) :
    Function.Bijective (sumClass e hU hY j) := by
  let hi := pointedIso (ZMod p) openComparison U Y hU hY j
  have hh := (ConcreteCategory.isIso_iff_bijective (toSum (axes U Y) (ZMod p) j)).mp hi
  exact hh.comp ((((e.rel (fat U Y)).coh j).symm.bijective).comp
    (point_bij (ZMod p) e U Y hU hY ringLaws
      (.inl (OrdinaryProducts.finite_homology _ _ hfin)) j))

include hc in
lemma sumClass_pure (b : Cups p (pt X)) (hb : IsCup b) (d k : ℕ)
    (a : H U (ZMod p) d) (z : H Y (ZMod p) k) :
    axisPull f t p (d+k) (sumClass e hU hY (d+k)
      (DirectSum.lof (ZMod p) _ _ (⟨(d,k),rfl⟩ : Diagonal (d+k))
        (cmp e (pt U) d a ⊗ₜ[ZMod p] cmp e (pt Y) k z))) =
      b d k (pullH f (ZMod p) d a) (pullH t (ZMod p) k z) := by
  obtain ⟨μ,hm,_⟩ := crossClasses (pt U) (pt Y) (ZMod p) (ZMod p) (ZMod p)
    (LinearMap.mul ℤ (ZMod p)) d k (.inr (pointedIso _ openComparison U Y hU hY _))
  have eq := pointedCross (ZMod p) e hc crossClasses crossClassNatural hU hY d k μ hm a z
  let E := (e.rel (fat U Y)).coh ((d+k : ℕ) : ℤ)
  have eq' := (congrArg E.symm eq).trans (E.symm_apply_apply (μ a z))
  exact (congrArg (fun w => axisPull f t p (d+k) (toSum (axes U Y) (ZMod p) (d+k) w)) eq').trans
    (cross_cup f t b hb d k μ hm a z)

include hc hY in
lemma binary (hfin : ProductTheorems.finiteCohomology (ZMod p) (space p n))
    (b : Cups p (pt X)) (hb : IsCup b) (f : BasedMap X (K (ZMod p) n))
    (t : BasedMap X Y) (h : ProductChart f t) (s : Sections f t) (j : ℕ) :
    Binary (cmp e) b f t j := by
  have a := EMLetters.cells (ZMod p) n
  have bij := sumClass_bij e a hY hfin j
  refine ⟨(axisPull f t p j).toAddMonoidHom.comp (sumClass e a hY j),
    (axis_inj f t h s p j).comp bij.1,?_,?_⟩
  · intro y hy
    obtain ⟨w,rfl⟩ := axis_image f t h s y hy
    obtain ⟨v,rfl⟩ := bij.2 w
    exact ⟨v,rfl⟩
  · intro d k hdk u z
    subst j
    exact sumClass_pure f t e hc a hY b hb d k u z

end Field
end Axis

/-- The ordered products give exactly the normalized positive rows. -/
theorem basis : Expected.basis := by
  intro p n hp odd hn c A x _ h M v q π s hπ hs hq hz ho b hb j hj i
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : ∀ d, Fintype (First p n d) := fun d => by
    let := first_finite hp odd hn d
    exact Fintype.ofFinite _
  obtain ⟨e,_,hc,_⟩ := ProductsCoefficients.scalarComparison.{0,0}
    OrdinaryProducts.comparison (ZMod p)
  have hf := finite_old_field c A x odd hn h (Axis.cmp e)
  choose t g ht hg using based_split M v q π hπ hq
  have hm : ∀ i j : ℕ, Mixed (j := j) c A x (b (i+1)) (π (i+1) 0) (t i) := by
    intro r d
    obtain ⟨a,ha,h0⟩ := head_section M v q π s hπ hs hq hz ho t ht r
    let sec : Axis.Sections (π (r+1) 0) (t r) :=
      ⟨a,s r 0,ha,projection_insert M v q π s hπ hs hz r 0,h0,fun z =>
        congrArg (fun k : BasedMap _ _ => k z) (tail_zero M v q π s hπ hs hq ho t ht r)⟩
    exact mixed_of_binary c A x (Axis.cmp e) (finite_monomials hp odd hn) h _ _ _
      (Axis.binary e hc (row_cells v r) hf _ (hb _) _ _
        (chart_of_split M v _ _ (g r) (hg r)) sec d)
  exact basis_of_mixed c A x M v q π s hπ hs hq hz b hb ho t ht hm h hj i

end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
