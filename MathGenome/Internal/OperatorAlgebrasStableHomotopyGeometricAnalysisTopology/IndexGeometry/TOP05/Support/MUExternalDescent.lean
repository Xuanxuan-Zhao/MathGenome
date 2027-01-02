import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUExternalDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP05.MUExternalDescent
open MUAdamsSpec TheoriesSpec AdamsSpec TowerSpec IndexGeometry.TOP05.Sequential
open OrthogonalSpec OrthogonalComparison ConvolutionSpec HomotopicalAlgebra
open MUExternalDescentSpec IndexGeometry.TOP05.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {a b m n k : ℕ}

def angle (t : I) := t.val * (Real.pi / 2)

/-- Perform successive plane rotations through the same angle. At the endpoint
    each crossing negates the moving coordinate, giving the factor in spin_end. -/
def spin (t : I) : (m k : ℕ) → (Fin (k+1) → ℝ) → Fin (k+1) → ℝ
  | 0, _, x => x
  | _+1, 0, x => x
  | m+1, k+1, x =>
    let c := Real.cos (angle t)
    let s := Real.sin (angle t)
    Fin.cons (c*x 0 + s*x 1)
      (spin t m k (Fin.cons (c*x 1 - s*x 0) (Fin.tail (Fin.tail x))))

lemma spin_zero (m k : ℕ) (x : Fin (k+1) → ℝ) : spin 0 m k x = x := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [spin,ih,angle,show (0 : I).val = 0 from rfl,zero_mul,Real.cos_zero,Real.sin_zero,
        one_mul,add_zero,sub_zero]
      change Fin.cons (x 0) (Fin.cons (Fin.tail x 0) (Fin.tail (Fin.tail x))) = x
      rw [Fin.cons_self_tail,Fin.cons_self_tail]

lemma spin_cont (m k : ℕ) (x : C(I, Fin (k+1) → ℝ)) :
    Continuous (fun t => spin t m k (x t)) := by
  induction m generalizing k with
  | zero => exact x.continuous
  | succ m ih =>
    cases k with
    | zero => exact x.continuous
    | succ k =>
      have ha : Continuous angle := by unfold angle; fun_prop
      let y : C(I, Fin (k+1) → ℝ) :=
        ⟨fun t => Fin.cons (Real.cos (angle t)*x t 1 - Real.sin (angle t)*x t 0)
          (Fin.tail (Fin.tail (x t))), by
          apply continuous_pi
          intro i
          cases i using Fin.cases <;> simp [Fin.tail] <;> fun_prop⟩
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => simp only [spin,Fin.cons_zero]; fun_prop
      | succ i => exact (continuous_apply i).comp (ih k y)

lemma spin_inner (t : I) (m k : ℕ) (x y : Fin (k+1) → ℝ) :
    ∑ i, spin t m k x i * spin t m k y i = ∑ i, x i * y i := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => x i * y i)]
      simp only [spin,Fin.cons_zero,Fin.cons_succ,ih]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i : Fin (k+1) => x i.succ * y i.succ)]
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail,Fin.succ_zero_eq_one]
      linear_combination (x 0*y 0+x 1*y 1) * Real.sin_sq_add_cos_sq (angle t)

lemma spin_end (x : Fin m → ℝ) (y : Fin n → ℝ) (r : ℝ) :
    spin 1 m (m+n) (Fin.cons r (Fin.append x y)) =
      Fin.append x (Fin.cons ((-1:ℝ)^m*r) y) := by
  induction m generalizing r with
  | zero =>
    have emp (b : ℕ) (z : Fin b → ℝ) :
        Fin.append x z = z ∘ Fin.cast (Nat.zero_add b) := Fin.append_left_nil _ _ rfl
    simp only [spin,emp,pow_zero,one_mul]
    funext i
    cases i using Fin.cases <;> simp [Fin.cons,Fin.cases]
  | succ m ih =>
    obtain ⟨u,w,rfl⟩ := Fin.exists_cons x
    rw [Fin.append_cons, Fin.append_cons]
    have aux {a b : ℕ} (h : a = b+1) (z : Fin b → ℝ) (w : Fin (b+1) → ℝ)
        (hz : spin 1 m b (Fin.cons (-r) z) = w) :
        spin 1 (m+1) a (Fin.cons r (Fin.cons u z ∘ Fin.cast h)) =
          Fin.cons u w ∘ Fin.cast (congrArg Nat.succ h) := by
      subst a
      change spin 1 (m+1) (b+1) (Fin.cons r (Fin.cons u z)) = Fin.cons u w
      simp only [spin,angle,show (1 : I).val = 1 from rfl,one_mul,Real.cos_pi_div_two,
        Real.sin_pi_div_two,zero_mul,zero_add,zero_sub,Fin.cons_zero,Fin.tail_cons]
      rw [hz]; rfl
    apply aux (Nat.add_right_comm m 1 n)
    rw [ih,pow_succ,mul_assoc,neg_one_mul]

def turn (m k : ℕ) (t : I) : J (k+1) (k+1) :=
  perm (fun x => WithLp.toLp 2 (spin t m k x.ofLp)) (by
    intro x y
    simpa [PiLp.inner_apply,Real.inner_apply] using spin_inner t m k y.ofLp x.ofLp)

lemma turn_cont (m k : ℕ) : Continuous (turn m k) := by
  apply OnePoint.continuous_coe.comp
  apply continuous_induced_rng.mpr
  refine Continuous.prodMk (continuous_pi fun x => ?_) continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (k+1) => ℝ)).comp
    (spin_cont m k (ContinuousMap.const _ x.ofLp))

lemma turn_zero (m k : ℕ) : turn m k 0 = OrthogonalSpec.unit _ := by
  apply jext
  intro x
  refine ⟨x,⟨_,rfl,?_⟩,sUnit x⟩
  change 0 + WithLp.toLp 2 (spin 0 m k x.ofLp) = x
  rw [zero_add,spin_zero]

lemma join_coords (x : V m) (y : V n) :
    (joinV x y).ofLp = Fin.append x.ofLp y.ofLp := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact congrArg (fun z : V m => z i) (fstJoin x y)
  | right i => rw [Fin.append_right]; exact congrArg (fun z : V n => z i) (sndJoin x y)

lemma std_coords (x : V m) (r : ℝ) :
    ((standard m r).vec + (standard m r).emb x).ofLp = Fin.cons r x.ofLp := by
  funext i
  cases i using Fin.cases <;>
    simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

lemma turn_circle (hm : Even m) (n : ℕ) (t : I) :
    compose (turn m (m+n) 1) (circle (m+n) t) =
      directSum (OrthogonalSpec.unit m) (circle n t) := by
  unfold circle
  split
  · apply jext
    intro z
    obtain ⟨x,y,rfl⟩ := decomp z
    refine ⟨_, (sSome _ _).comp ?_, (sUnit x).ds (sSome _ y)⟩
    refine ⟨_,rfl,?_⟩
    rw [show (0:V (m+n+1)) + _ = _ from zero_add _]
    apply WithLp.ofLp_injective
    change spin 1 m (m+n) _ = _
    rw [std_coords,join_coords,join_coords,std_coords,spin_end,hm.neg_one_pow,one_mul]
  · rfl

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable {A B C : Sp.{0}}

def pairLoop (d : Day A B C) (x : CubicalLoop a (A.val.level m))
    (y : CubicalLoop b (B.val.level n)) : CubicalLoop (a+b) (C.val.level (m+n)) := by
  let l (z : Fin (a+b) → I) := z ∘ Fin.castAdd b
  let r (z : Fin (a+b) → I) := z ∘ Fin.natAdd a
  have hl : Continuous l := continuous_pi fun _ => continuous_apply _
  have hr : Continuous r := continuous_pi fun _ => continuous_apply _
  refine ⟨⟨fun z => d.p m n (x (l z)) (y (r z)),?_⟩,?_⟩
  · exact ((pairing d).cont m n).comp
      (@intoK.{0} _ (A.val.level m × B.val.level n) _ instTopologicalSpaceProd _ _
        ((x.1.continuous.comp hl).prodMk (y.1.continuous.comp hr)))
  · rintro z ⟨i,hi⟩
    change d.p m n (x (l z)) (y (r z)) = _
    cases i using Fin.addCases with
    | left i =>
      rw [GenLoop.boundary x (l z) ⟨i,hi⟩]
      exact (pairing d).left _ _ _
    | right i =>
      rw [GenLoop.boundary y (r z) ⟨i,hi⟩]
      exact (pairing d).right _ _ _

lemma pair_apply (d : Day A B C) (x : CubicalLoop a (A.val.level m))
    (y : CubicalLoop b (B.val.level n)) (s t) :
    pairLoop d x y (Fin.append s t) = d.p m n (x s) (y t) := by
  change d.p m n (x (Fin.append s t ∘ Fin.castAdd b)) (y (Fin.append s t ∘ Fin.natAdd a)) = _
  rw [show Fin.append s t ∘ Fin.castAdd b = s from funext (Fin.append_left s t),
      show Fin.append s t ∘ Fin.natAdd a = t from funext (Fin.append_right s t)]

lemma pair_hom (d : Day A B C) (x : CubicalLoop a (A.val.level m))
    {y z : CubicalLoop b (B.val.level n)} (h : GenLoop.Homotopic y z) :
    GenLoop.Homotopic (pairLoop d x y) (pairLoop d x z) := by
  obtain ⟨H⟩ := h
  let l (v : Fin (a+b) → I) := v ∘ Fin.castAdd b
  let r (v : Fin (a+b) → I) := v ∘ Fin.natAdd a
  have hl : Continuous l := continuous_pi fun _ => continuous_apply _
  have hr : Continuous r := continuous_pi fun _ => continuous_apply _
  refine ⟨{ toFun := fun p => d.p m n (x (l p.2)) (H (p.1,r p.2))
            continuous_toFun := ((pairing d).cont m n).comp
              (@intoK.{0} _ (A.val.level m × B.val.level n) _ instTopologicalSpaceProd _ _
                ((x.1.continuous.comp (hl.comp continuous_snd)).prodMk
                  (H.continuous.comp (continuous_fst.prodMk (hr.comp continuous_snd)))))
            map_zero_left := fun v => congrArg (d.p m n (x (l v))) (H.map_zero_left _)
            map_one_left := fun v => congrArg (d.p m n (x (l v))) (H.map_one_left _)
            prop' := ?_ }⟩
  rintro t v ⟨i,hi⟩
  change d.p m n (x (l v)) (H (t,r v)) = d.p m n (x (l v)) (y (r v))
  cases i using Fin.addCases with
  | left i =>
    rw [GenLoop.boundary x (l v) ⟨i,hi⟩]
    exact ((pairing d).left _ _ _).trans ((pairing d).left _ _ _).symm
  | right i => exact congrArg _ (H.prop' t (r v) ⟨i,hi⟩)

def advance {X : Sp.{0}} (x : CubicalLoop a (X.val.level m)) :
    CubicalLoop (a+1) (X.val.level (m+1)) :=
  mapLoop ((restrict X).obj.structureMap m) (suspendLoop x)

lemma advance_apply {X : Sp.{0}} (x : CubicalLoop a (X.val.level m)) (s : Fin a → I) (t : I) :
    advance (X := X) x (Fin.snoc s t) = X.val.act (circle m t) (x s) := by
  let v : Fin (a+1) → I := Fin.snoc s t
  change X.val.act (circle m (v (Fin.last a))) (x (Fin.init v)) = _
  unfold v
  rw [Fin.snoc_last,Fin.init_snoc]

/-- The cube coordinate is last on both sides. The new real coordinate in the
    spectrum level must cross the first block, which has even dimension. -/
lemma pair_advance (d : Day A B C) (hm : Even m) (x : CubicalLoop a (A.val.level m))
    (y : CubicalLoop b (B.val.level n)) :
    GenLoop.Homotopic (advance (X := C) (pairLoop d x y))
      (pairLoop (a := a) (b := b+1) (m := m) (n := n+1) d x (advance (X := B) y)) := by
  let z := advance (X := C) (pairLoop d x y)
  refine ⟨{ toFun := fun p => C.val.act (turn m (m+n) p.1) (z p.2)
            continuous_toFun := (C.property.continuous _ _).comp
              (((turn_cont m _).comp continuous_fst).prodMk (z.1.continuous.comp continuous_snd))
            map_zero_left := fun v => by
              change C.val.act (turn m (m+n) 0) (z v) = z v
              rw [turn_zero,C.property.identity]
            map_one_left := ?_
            prop' := fun t v hv => by
              change C.val.act _ (z v) = z v
              rw [GenLoop.boundary z v hv,C.property.based] }⟩
  intro v
  obtain ⟨s,t,rfl⟩ : ∃ s t, Fin.append (m := a) (n := b+1) s t = v :=
    ⟨_,_,Fin.append_castAdd_natAdd⟩
  obtain ⟨w,r,rfl⟩ : ∃ (w : Fin b → I) (r : I), (Fin.snoc w r : Fin (b+1) → I) = t := ⟨_,_,Fin.snoc_init_self t⟩
  change C.val.act (turn m (m+n) 1) (advance (X := C) (pairLoop d x y) _) =
    pairLoop (a := a) (b := b+1) (m := m) (n := n+1) d x (advance (X := B) y) _
  rw [pair_apply,Fin.append_snoc,advance_apply,advance_apply,pair_apply,
    ← C.property.composition,turn_circle hm]
  have e := (pairing d).nat (OrthogonalSpec.unit m) (circle n r) (x s) (y w)
  rw [A.property.identity] at e
  exact e.symm

open CategoryTheory.Limits
variable {j p q : ℤ} {i l : ℕ}

def pack (C : Sp.{0}) (j : ℤ) (i : ℕ) (hm : m = tailStart j+i)
    (ha : a = excessDegree j+i+2) (x : CubicalLoop a (C.val.level m)) :
    stablePi (restrict C).obj j := by
  subst a m
  exact value (Y := restrict C) (j := j) (i := i) x

lemma pack_hom (C : Sp.{0}) (j : ℤ) (i : ℕ) (hm : m = tailStart j+i)
    (ha : a = excessDegree j+i+2) {x y : CubicalLoop a (C.val.level m)}
    (h : GenLoop.Homotopic x y) : pack C j i hm ha x = pack C j i hm ha y := by
  subst a m
  apply congrArg (colimit.ι (stablePiDiagram (restrict C).obj j) i)
  exact Quotient.sound h

lemma pack_advance (C : Sp.{0}) (j : ℤ) (i : ℕ) (hm : m = tailStart j+i)
    (ha : a = excessDegree j+i+2) (x : CubicalLoop a (C.val.level m)) :
    pack C j (i+1) (congrArg Nat.succ hm) (congrArg Nat.succ ha) (advance (X := C) x) =
      pack C j i hm ha x := by
  subst a m
  let F := stablePiDiagram (restrict C).obj j
  have e := ConcreteCategory.congr_hom (colimit.w F (homOfLE (Nat.le_succ i)))
    (StableModel.Cubes.cl (E := (restrict C).obj) (j := j) (m := i) x)
  unfold F at e
  rw [ConcreteCategory.comp_apply,StableModel.Cubes.clNext] at e
  exact e

lemma pack_map {D : Sp.{0}} (f : C ⟶ D) (j : ℤ) (i : ℕ) (hm : m = tailStart j+i)
    (ha : a = excessDegree j+i+2) (x : CubicalLoop a (C.val.level m)) :
    (stableGroupFunctor j).map (restriction.map f) (pack C j i hm ha x) =
      pack D j i hm ha (mapLoop ((show Map _ _ from f).level m) x) := by
  subst a m
  have h := ConcreteCategory.congr_hom
    (ι_colimMap (stablePiNatTrans (restriction.map f).hom j) i) (Quotient.mk' x)
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  exact h

lemma pack_eq (C : Sp.{0}) (j : ℤ) (i : ℕ) (hm : m = tailStart j+i)
    (ha : a = excessDegree j+i+2) (x : CubicalLoop a (C.val.level m))
    (z : Cube (restrict C) j i)
    (h : ∀ s, HEq (x s) (z (s ∘ (finCongr ha).symm))) :
    pack C j i hm ha x = value z := by
  subst a m
  have e : x = z := GenLoop.ext _ _ fun s => eq_of_heq (h s)
  subst x
  rfl

lemma representatives (B : Sp.{0}) (q : ℤ) (z : stablePi (restrict B).obj q) :
    ∃ (i : ℕ) (y : Cube (restrict B) q i), value y = z := by
  obtain ⟨i,⟨y⟩,rfl⟩ := Concrete.colimit_exists_rep (stablePiDiagram (restrict B).obj q) z
  exact ⟨i,y,rfl⟩

/-- A function on representatives compatible with homotopy and a single
    transition descends through the filtered colimit of abelian groups. -/
lemma descendCubes (B : Sp.{0}) (q : ℤ) {T : Type}
    (f : ∀ i, Cube (restrict B) q i → T)
    (hom : ∀ i y z, GenLoop.Homotopic y z → f i y = f i z)
    (step : ∀ i y, f (i+1) (advance (X := B) (m := tailStart q+i)
      (a := excessDegree q+i+2) y) = f i y) :
    ∃ g : stablePi (restrict B).obj q → T, ∀ i y, g (value (i := i) (j := q)
      (Y := restrict B) y) = f i y := by
  let F := stablePiDiagram (restrict B).obj q
  let u : ∀ i, F.obj i → T := fun i => Quotient.lift (f i) (hom i)
  have compat (i k : ℕ) (s : i ⟶ k) (y : F.obj i) : u k (F.map s y) = u i y := by
    have h := leOfHom s
    induction k,h using Nat.le_induction with
    | base => rw [Subsingleton.elim s (𝟙 _),CategoryTheory.Functor.map_id]; rfl
    | succ k hk ih =>
      rw [Subsingleton.elim s (homOfLE hk ≫ homOfLE (Nat.le_succ k)),
        Functor.map_comp,ConcreteCategory.comp_apply,← ih (homOfLE hk)]
      generalize F.map (homOfLE hk) y = z
      obtain ⟨z⟩ := z
      change u _ ((stablePiDiagram _ _).map _ (StableModel.Cubes.cl
        (E := (restrict B).obj) (j := q) (m := k) z)) = _
      rw [StableModel.Cubes.clNext]
      exact step k z
  choose idx rep eq using representatives B q
  refine ⟨fun z => f (idx z) (rep z),fun i y => ?_⟩
  let z := value (Y := restrict B) (j := q) (i := i) y
  obtain ⟨k,s,t,h⟩ := Concrete.colimit_exists_of_rep_eq F
    (i := idx z) (j := i) (Quotient.mk' (rep z)) (Quotient.mk' y) (eq z)
  exact (compat _ _ s _).symm.trans ((congrArg (u k) h).trans (compat _ _ t _))

def productValue (d : Day A B C) (p q : ℤ) (i j : ℕ) (x : Cube (restrict A) p i)
    (y : Cube (restrict B) q j) : stablePi (restrict C).obj (p+q) :=
  pack C (p+q) (tailStart p+i+(tailStart q+j)-tailStart (p+q))
    (m := tailStart p+i+(tailStart q+j)) (a := excessDegree p+i+2+(excessDegree q+j+2))
    (by unfold tailStart; omega) (by unfold tailStart excessDegree; omega)
    (pairLoop (m := tailStart p+i) (n := tailStart q+j)
      (a := excessDegree p+i+2) (b := excessDegree q+j+2) d x y)

lemma product_step (d : Day A B C) (p q : ℤ) (i j : ℕ) (hm : Even (tailStart p+i))
    (x : Cube (restrict A) p i) (y : Cube (restrict B) q j) :
    productValue d p q i (j+1) x (advance (X := B) (m := tailStart q+j)
      (a := excessDegree q+j+2) y) = productValue d p q i j x y := by
  let l := tailStart p+i+(tailStart q+j)-tailStart (p+q)
  have h : tailStart p+i+(tailStart q+j) = tailStart (p+q)+l := by
    unfold l tailStart; omega
  have v : excessDegree p+i+2+(excessDegree q+j+2) = excessDegree (p+q)+l+2 := by
    unfold l tailStart excessDegree; omega
  have e := (pack_hom C (p+q) (l+1) (congrArg Nat.succ h) (congrArg Nat.succ v)
    (pair_advance d hm x y)).symm.trans (pack_advance C (p+q) l h v _)
  unfold productValue
  have hl : tailStart p+i+(tailStart q+(j+1))-tailStart (p+q) = l+1 := by omega
  simp only [hl]
  exact e

lemma productLift (d : Day A B C) (p q : ℤ) (i : ℕ) (hm : Even (tailStart p+i))
    (x : Cube (restrict A) p i) :
    ∃ g : stablePi (restrict B).obj q → stablePi (restrict C).obj (p+q),
      ∀ j (y : Cube (restrict B) q j), g (value y) = productValue d p q i j x y := by
  apply descendCubes B q (fun j => productValue d p q i j x)
  · intro j y z h
    exact pack_hom C _ _ _ _ (pair_hom d x h)
  · intro j y
    exact product_step d p q i j hm x y

lemma product_eq (d : Day A B C) (p q : ℤ) (i j l : ℕ)
    (h : tailStart (p+q)+l = tailStart p+i+(tailStart q+j))
    (v : excessDegree p+i+2+(excessDegree q+j+2) = excessDegree (p+q)+l+2)
    (x : Cube (restrict A) p i) (y : Cube (restrict B) q j) (z : Cube (restrict C) (p+q) l)
    (e : ∀ s t, HEq (d.p (tailStart p+i) (tailStart q+j) (x s) (y t))
      (z (Fin.append s t ∘ (finCongr v).symm))) :
    productValue d p q i j x y = value z := by
  unfold productValue
  have hl : tailStart p+i+(tailStart q+j)-tailStart (p+q) = l := by omega
  simp only [hl]
  apply pack_eq
  intro w
  obtain ⟨s,t,rfl⟩ : ∃ (s : Fin (excessDegree p+i+2) → I) (t : Fin (excessDegree q+j+2) → I),
      Fin.append s t = w := ⟨_,_,Fin.append_castAdd_natAdd⟩
  rw [pair_apply]
  exact e s t

variable {P : TheoriesSpec.Presentation.{0}}

lemma product_map (P : TheoriesSpec.Presentation.{0}) {D : Sp.{0}} (f : B ⟶ D)
    (p q : ℤ) (i j : ℕ) (x : Cube (restrict A) p i) (y : Cube (restrict B) q j) :
    letI := P.strict
    (stableGroupFunctor (p+q)).map (restriction.map (A ◁ f))
      (productValue (P.d A B) p q i j x y) =
        productValue (P.d A D) p q i j x (mapLoop ((show Map _ _ from f).level _) y) := by
  let := P.strict
  unfold productValue
  rw [pack_map,← id_tensorHom]
  apply congrArg
  apply GenLoop.ext
  intro w
  obtain ⟨s,t,rfl⟩ : ∃ (s : Fin (excessDegree p+i+2) → I) (t : Fin (excessDegree q+j+2) → I),
      Fin.append s t = w := ⟨_,_,Fin.append_castAdd_natAdd⟩
  rw [pair_apply]
  change (show Map _ _ from (𝟙 A ⊗ₘ f)).level _ (pairLoop _ _ _ (Fin.append s t)) = _
  rw [pair_apply]
  exact P.maps (𝟙 A) f _ _ _ _

lemma unit_strict (P : TheoriesSpec.Presentation.{0}) (A : Sp.{0}) (m : ℕ)
    (x : A.val.level m) :
    letI := P.strict
    (P.d A _).p m 0 x (P.s 0 ⟨OrthogonalSpec.unit 0⟩) =
      (show Map _ _ from (ρ_ A).inv).level m x := by
  let := P.strict
  obtain ⟨l,r,h,g⟩ := P.unitors m
  have er : r = OrthogonalSpec.unit m := by
    apply jext
    intro z
    refine ⟨z,?_,sUnit z⟩
    have u := ofReal (h z).2
    have hz : joinV z (0 : V 0) = z := joinZero _ _
    rwa [hz] at u
  have eg := (g A x).2
  rw [er,A.property.identity] at eg
  have eq := congrArg (fun f : A ⊗ (𝟙_ Sp.{0}) ⟶ A ⊗ (𝟙_ Sp.{0}) =>
    (show Map _ _ from f).level m ((P.d A _).p m 0 x (P.s 0 ⟨OrthogonalSpec.unit 0⟩)))
    (ρ_ A).hom_inv_id
  exact eq.symm.trans (congrArg ((show Map _ _ from (ρ_ A).inv).level m) eg)

lemma unit_product (P : TheoriesSpec.Presentation.{0}) (A : Sp.{0}) (p : ℤ) (i : ℕ)
    (hm : Even (tailStart p+i)) (x : Cube (restrict A) p i) :
    letI := P.strict
    HEq (productValue (P.d A _) p 0 i 0 x (unitCube P))
      ((stableGroupFunctor p).map (restriction.map (ρ_ A).inv) (value x)) := by
  let := P.strict
  let U := 𝟙_ Sp.{0}
  let C := A ⊗ U
  let d := P.d A U
  let m := tailStart p+i
  let a := excessDegree p+i+2
  let u := unitStart P
  let y := advance (X := U) u
  let b := pairLoop (m := m) (a := a) d x u
  have eb : b = mapLoop ((show Map _ _ from (ρ_ A).inv).level m) x := by
    apply GenLoop.ext
    intro s
    have h := pair_apply (m := m) (a := a) d x u s Fin.elim0
    rw [Fin.append_elim0] at h
    exact h.trans (unit_strict P A m (x s))
  have e0 : pack C p i rfl rfl b =
      (stableGroupFunctor p).map (restriction.map (ρ_ A).inv) (value x) := by
    rw [eb]
    exact (pack_map (ρ_ A).inv p i rfl rfl x).symm
  have e1 := (pack_hom C p (i+1) rfl rfl
    (pair_advance (a := a) d hm x u)).symm.trans (pack_advance C p i rfl rfl b)
  have e2 := (pack_hom C p (i+2) rfl rfl
    (pair_advance (a := a) d hm x y)).symm.trans
      (pack_advance C p (i+1) rfl rfl (pairLoop (m := m) (a := a) d x y))
  have e := e2.trans (e1.trans e0)
  unfold productValue
  simp only [add_zero (a := p)]
  have hl : tailStart p+i+(tailStart 0+0)-tailStart p = i+2 := by
    change tailStart p+i+2-tailStart p = i+2
    omega
  simp only [hl]
  have aux (j : ℤ) (hj : j = p) (h : m+2 = tailStart j+(i+2))
      (v : a+2 = excessDegree j+(i+2)+2) :
      HEq (pack C j (i+2) h v (pairLoop (m := m) (a := a) d x (unitCube P)))
        ((stableGroupFunctor p).map (restriction.map (ρ_ A).inv) (value x)) := by
    subst j
    exact heq_of_eq e
  exact aux _ (add_zero p) (by rw [add_zero]; rfl) (by rw [add_zero]; rfl)

abbrev rawGroup (j : ℤ) := restriction ⋙ stableGroupFunctor.{0} j ⋙ forget AddCommGrpCat
abbrev hoGroup (j : ℤ) := homotopy.{0} j ⋙ forget AddCommGrpCat

lemma rawAction (P : TheoriesSpec.Presentation.{0}) (A : Sp.{0}) (p q : ℤ) (i : ℕ)
    (hm : Even (tailStart p+i)) (x : Cube (restrict A) p i) :
    letI := P.strict
    ∃ f : rawGroup q ⟶ tensorLeft A ⋙ rawGroup (p+q),
      ∀ B j (y : Cube (restrict B) q j), f.app B (value y) = productValue (P.d A B) p q i j x y := by
  let := P.strict
  choose g hg using fun B => productLift (P.d A B) p q i hm x
  refine ⟨⟨fun B => ↾(g B),?_⟩,hg⟩
  intro B D f
  ext z
  obtain ⟨j,y,rfl⟩ := representatives B q z
  change g D ((stableGroupFunctor q).map (restriction.map f) (value y)) =
    (stableGroupFunctor (p+q)).map (restriction.map (A ◁ f)) (g B (value y))
  have h : (stableGroupFunctor q).map (restriction.map f) (value y) =
      value (Y := restrict D) (j := q) (i := j) (mapLoop ((show Map _ _ from f).level _) y) :=
    pack_map f q j rfl rfl y
  rw [h,hg,hg,product_map]

def readingIso (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P) (j : ℤ) :
    orthQ ⋙ homotopy j ≅ restriction ⋙ stableGroupFunctor j :=
  Functor.isoWhiskerRight e (homotopy j) ≪≫ Functor.isoWhiskerLeft restriction (ι j)

lemma read_map (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P)
    (j : ℤ) (f : A ⟶ B) (x : stablePi (restrict A).obj j) :
    (readingIso e ι j).inv.app B ((stableGroupFunctor j).map (restriction.map f) x) =
      (homotopy j).map (orthQ.map f) ((readingIso e ι j).inv.app A x) :=
  ConcreteCategory.congr_hom ((readingIso e ι j).inv.naturality f) x

/-- Transport the action along both comparison isomorphisms on cofibrants,
    then use localization to obtain naturality for arbitrary stable maps. -/
lemma localized (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P) :
    letI := P.model
    letI := P.strict
    letI := P.closedCof
    letI := P.derived
    letI := P.braiding
    letI := P.descent
    let L := CofibrantObject.ι ⋙ orthQ.{0}
    ∀ (X : CofibrantObject Sp.{0}) (p q : ℤ) (i : ℕ),
      Even (tailStart p+i) → ∀ (x : Cube (restrict X.obj) p i),
      ∃ D : hoGroup q ⟶ tensorLeft (L.obj X) ⋙ hoGroup (p+q),
        ∀ (Z : CofibrantObject Sp.{0}) j (y : Cube (restrict Z.obj) q j),
        D.app (L.obj Z) (read e ι y) =
          (homotopy (p+q)).map (Functor.Monoidal.μIso L X Z).inv
            ((readingIso e ι (p+q)).inv.app (X.obj ⊗ Z.obj)
              (productValue (P.d X.obj Z.obj) p q i j x y)) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  have : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  let L := CofibrantObject.ι ⋙ orthQ.{0}
  let W := weakEquivalences (CofibrantObject Sp.{0})
  intro _ X p q i hm x
  obtain ⟨f,hf⟩ := rawAction P X.obj p q i hm x
  let r (k : ℤ) : orthQ ⋙ hoGroup k ≅ rawGroup k :=
    Functor.isoWhiskerRight (readingIso e ι k) (forget AddCommGrpCat)
  let a : orthQ ⋙ hoGroup q ⟶ tensorLeft X.obj ⋙ orthQ ⋙ hoGroup (p+q) :=
    (r q).hom ≫ f ≫ Functor.whiskerLeft (tensorLeft X.obj) (r (p+q)).inv
  let c := Functor.Monoidal.commTensorLeft L X
  let v : L ⋙ hoGroup q ⟶ L ⋙ tensorLeft (L.obj X) ⋙ hoGroup (p+q) :=
    Functor.whiskerLeft CofibrantObject.ι a ≫ Functor.whiskerRight c.inv (hoGroup (p+q))
  refine ⟨Localization.liftNatTrans L W (L ⋙ hoGroup q)
    (L ⋙ tensorLeft (L.obj X) ⋙ hoGroup (p+q)) (hoGroup q)
    (tensorLeft (L.obj X) ⋙ hoGroup (p+q)) v,?_⟩
  intro Z j y
  rw [Localization.liftNatTrans_app]
  change (homotopy (p+q)).map (Functor.Monoidal.μIso L X Z).inv
    ((readingIso e ι (p+q)).inv.app (X.obj ⊗ Z.obj)
      (f.app Z.obj ((readingIso e ι q).hom.app Z.obj
        ((readingIso e ι q).inv.app Z.obj (value y))))) = _
  rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id_app,ConcreteCategory.id_apply,hf]

lemma unit_transport (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P) :
    letI := P.model
    letI := P.strict
    letI := P.closedCof
    letI := P.derived
    letI := P.braiding
    letI := P.descent
    let L := CofibrantObject.ι ⋙ orthQ.{0}
    ∀ (X : CofibrantObject Sp.{0}) (p : ℤ) (i : ℕ) (x : Cube (restrict X.obj) p i)
      (k : ℤ), k = p →
    ∀ z : stablePi (restrict (X.obj ⊗ 𝟙_ Sp.{0})).obj k,
      HEq z ((stableGroupFunctor p).map (restriction.map (ρ_ X.obj).inv) (value x)) →
      HEq ((homotopy k).map (Functor.Monoidal.μIso L X (𝟙_ _)).inv
        ((readingIso e ι k).inv.app (X.obj ⊗ 𝟙_ Sp.{0}) z))
        ((homotopy p).map ((ρ_ (L.obj X)).inv ≫ L.obj X ◁ (Functor.Monoidal.εIso L).hom)
          (read e ι x)) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  intro L X p i x k hk z hz
  subst k
  rw [eq_of_heq hz,read_map]
  apply heq_of_eq
  change (homotopy p).map (Functor.Monoidal.μIso L X (𝟙_ _)).inv
    ((homotopy p).map (L.map (ρ_ X).inv) (read e ι x)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Functor.Monoidal.map_rightUnitor_inv,
    Category.assoc,Category.assoc]
  change (homotopy p).map (_ ≫ _ ≫ (Functor.Monoidal.μIso L X (𝟙_ _)).hom ≫
    (Functor.Monoidal.μIso L X (𝟙_ _)).inv) _ = _
  rw [Iso.hom_inv_id,Category.comp_id]
  rfl

theorem descent : MUExternalDescentSpec.descent := by
  intro P e ι
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  intro X p i hm x q
  obtain ⟨D,hD⟩ := localized e ι X p q i hm x
  refine ⟨fun Y a => D.app Y a,?_,?_,?_⟩
  · intro Y W f a
    exact ConcreteCategory.congr_hom (D.naturality f) a
  · intro Z j l _ h v y z hz
    have eq := hD Z j y
    rw [product_eq (P.d X.obj Z.obj) p q i j l h v x y z hz] at eq
    exact eq
  · intro h a ha
    subst q
    rw [eq_of_heq ha]
    let Z := 𝟙_ (CofibrantObject Sp.{0})
    exact (heq_of_eq (hD Z 0 (unitCube P))).trans
      (unit_transport e ι X p i x (p+0) (add_zero p) _ (unit_product P X.obj p i hm x))

end IndexGeometry.TOP05.MUExternalDescent
