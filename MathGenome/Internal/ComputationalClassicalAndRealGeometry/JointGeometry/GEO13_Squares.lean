import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_HigherDiagonals
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Squares

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section

open CategoryTheory Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped TensorProduct Simplicial

universe w

namespace JointGeometry.Squares

open HigherDiagonals.Specs JointGeometry.Squares.Specs

private abbrev evalTensor {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (a : M →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂) :
    M ⊗[F₂] N →ₗ[F₂] F₂ :=
  (LinearMap.mul' F₂ F₂).comp (TensorProduct.map a b)

@[simp] private theorem evalTensor_tmul {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (a : M →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂)
    (x : M) (y : N) :
    evalTensor a b (x ⊗ₜ[F₂] y) = a x * b y := by
  simp [evalTensor, LinearMap.mul'_apply]

private theorem evalTensor_add_left {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (a a' : M →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂)
    (x : M ⊗[F₂] N) :
    evalTensor (a+a') b x = evalTensor a b x + evalTensor a' b x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp [add_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

private theorem evalTensor_add_right {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (a : M →ₗ[F₂] F₂) (b b' : N →ₗ[F₂] F₂)
    (x : M ⊗[F₂] N) :
    evalTensor a (b+b') x = evalTensor a b x + evalTensor a b' x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp [mul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

private theorem evalTensor_swap {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (a : M →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂)
    (x : N ⊗[F₂] M) :
    evalTensor a b (TensorProduct.comm F₂ N M x) = evalTensor b a x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem evalTensor_map {M N M' N' : Type w}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [AddCommGroup M'] [Module F₂ M'] [AddCommGroup N'] [Module F₂ N']
    (a : M' →ₗ[F₂] F₂) (b : N' →ₗ[F₂] F₂) (f : M →ₗ[F₂] M') (g : N →ₗ[F₂] N')
    (x : M ⊗[F₂] N) :
    evalTensor a b (TensorProduct.map f g x) = evalTensor (a.comp f) (b.comp g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem cupI_apply (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a : NormalizedCochain S p) (b : NormalizedCochain S q)
    (x : C S m) :
    cupI D h a b x = evalTensor a b (D i S m x ⟨(p,q), h⟩) := rfl

theorem cupI_add_left (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a a' : NormalizedCochain S p) (b : NormalizedCochain S q) :
    cupI D h (a+a') b = cupI D h a b + cupI D h a' b := by
  ext x
  simp only [cupI_apply, LinearMap.add_apply, evalTensor_add_left]

theorem cupI_add_right (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a : NormalizedCochain S p) (b b' : NormalizedCochain S q) :
    cupI D h a (b+b') = cupI D h a b + cupI D h a b' := by
  ext x
  simp only [cupI_apply, LinearMap.add_apply, evalTensor_add_right]

@[simp] theorem cupI_zero_left (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (b : NormalizedCochain S q) : cupI D h (0 : NormalizedCochain S p) b = 0 := by
  have e := cupI_add_left D h (0 : NormalizedCochain S p) 0 b
  rw [zero_add, ZModModule.add_self] at e
  exact e

@[simp] theorem cupI_zero_right (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a : NormalizedCochain S p) : cupI D h a (0 : NormalizedCochain S q) = 0 := by
  have e := cupI_add_right D h a (0 : NormalizedCochain S q) 0
  rw [zero_add, ZModModule.add_self] at e
  exact e

theorem cupI_natural (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S T : SSet.{w}} (f : S ⟶ T) {p q m i : ℕ} (h : p+q = m+i)
    (a : NormalizedCochain T p) (b : NormalizedCochain T q) :
    (cupI D h a b).comp ((normalizedMap f).f m).hom =
      cupI D h (a.comp ((normalizedMap f).f p).hom) (b.comp ((normalizedMap f).f q).hom) := by
  ext x
  simp only [LinearMap.comp_apply, cupI_apply]
  rw [← hD.1 i f m x]
  exact evalTensor_map a b _ _ _

@[simp] private theorem normalizedCoboundary_apply {S : SSet.{w}} {p : ℕ}
    (a : NormalizedCochain S p) (x : C S (p+1)) :
    normalizedCoboundary S p a x = a (((normalized S).d (p+1) p).hom x) := rfl

private theorem evalTensor_boundary {S : SSet.{w}} {p q N : ℕ} (h : p+q = N)
    (a : NormalizedCochain S p) (b : NormalizedCochain S q) (x : Total S (N+1)) :
    evalTensor a b (totalBoundary S N x ⟨(p,q),h⟩) =
      evalTensor (normalizedCoboundary S p a) b
        (x ⟨(p+1,q), by omega⟩) +
      evalTensor a (normalizedCoboundary S q b)
        (x ⟨(p,q+1), by omega⟩) := by
  change evalTensor a b (_ + _) = _
  rw [map_add]
  congr 1
  · exact evalTensor_map a b _ LinearMap.id _
  · exact evalTensor_map a b LinearMap.id _ _

private theorem evalTensor_norm {S : SSet.{w}} {p q N : ℕ} (h : p+q = N)
    (a : NormalizedCochain S p) (b : NormalizedCochain S q) (x : Total S N) :
    evalTensor a b (norm S N x ⟨(p,q),h⟩) =
      evalTensor a b (x ⟨(p,q),h⟩) + evalTensor b a (x ⟨(q,p), by omega⟩) := by
  change evalTensor a b (_ + _) = _
  rw [map_add]
  exact congrArg (fun z => evalTensor a b (x ⟨(p,q),h⟩) + z)
    (evalTensor_swap a b (x ⟨(q,p), by omega⟩))

private theorem cast_operation_apply {S : SSet.{w}} {m N N' p q : ℕ}
    (e : N = N') (h : p+q = N') (F : C S m →ₗ[F₂] Total S N) (x : C S m) :
    (cast (congrArg (fun k => C S m →ₗ[F₂] Total S k) e) F) x ⟨(p,q), h⟩ =
      F x ⟨(p,q), h.trans e.symm⟩ := by
  subst N'
  rfl

theorem cupI_coboundary_zero (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S : SSet.{w}} {p q m : ℕ} (h : p+q = m+0)
    (a : NormalizedCochain S p) (b : NormalizedCochain S q) :
    normalizedCoboundary S m (cupI D h a b) =
      cupI D (i := 0) (by omega) (normalizedCoboundary S p a) b +
        cupI D (i := 0) (by omega) a (normalizedCoboundary S q b) := by
  ext x
  have e := LinearMap.congr_fun (hD.2.1 S m) x
  change totalBoundary S m (D 0 S (m+1) x) =
    D 0 S m (((normalized S).d (m+1) m).hom x) at e
  simp only [normalizedCoboundary_apply, cupI_apply, LinearMap.add_apply]
  rw [← e]
  exact evalTensor_boundary h a b _

theorem cupI_coboundary_succ (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S : SSet.{w}} {p q m i : ℕ} (h : p+q = m+(i+1))
    (a : NormalizedCochain S p) (b : NormalizedCochain S q) :
    normalizedCoboundary S m (cupI D h a b) =
      cupI D (i := i+1) (by omega) (normalizedCoboundary S p a) b +
        cupI D (i := i+1) (by omega) a (normalizedCoboundary S q b) +
        (cupI D (i := i) (by omega) a b + cupI D (i := i) (by omega) b a) := by
  ext x
  let z : Split (m+1+i) := ⟨(p,q), by omega⟩
  let e : m+(i+1) = m+1+i := by omega
  let d := ((normalized S).d (m+1) m).hom
  have ed := LinearMap.congr_fun (hD.2.2 i S (m+1)) x
  change totalBoundary S (m+1+i) (D (i+1) S (m+1) x) +
      (cast (congrArg (fun k => C S m →ₗ[F₂] Total S k) e) (D (i+1) S m)) (d x) =
    norm S (m+1+i) (D i S (m+1) x) at ed
  have eqn := congrArg (fun t : Total S (m+1+i) => evalTensor a b (t z)) ed
  change evalTensor a b (_ + _) = _ at eqn
  rw [map_add, cast_operation_apply e z.property, evalTensor_norm z.property,
    evalTensor_boundary z.property] at eqn
  simp only [normalizedCoboundary_apply, cupI_apply, LinearMap.add_apply]
  refine (show _ = (_ + _) + ((_ + _) + _) from ?_).trans
    (congrArg (fun z => (_ + _) + z) eqn)
  exact (show ∀ a b : F₂, a + (a + b) = b from fun a b => by
    rw [← add_assoc, ZModModule.add_self, zero_add]) _ _ |>.symm


@[simp] private theorem normalizedCoboundary_squared {S : SSet.{w}} {n : ℕ}
    (a : NormalizedCochain S n) :
    normalizedCoboundary S (n+1) (normalizedCoboundary S n a) = 0 := by
  ext x
  simp only [normalizedCoboundary_apply, LinearMap.zero_apply]
  have e := congrArg (fun f : (normalized S).X (n+2) ⟶ (normalized S).X n => f x)
    ((normalized S).d_comp_d (n+2) (n+1) n)
  change ((normalized S).d (n+1) n).hom (((normalized S).d (n+2) (n+1)).hom x) = 0 at e
  rw [e, map_zero]

theorem cupI_self_closed (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S : SSet.{w}} {n m i : ℕ} (h : n+n = m+i) (a : NormalizedCochain S n)
    (ha : normalizedCoboundary S n a = 0) :
    normalizedCoboundary S m (cupI D h a a) = 0 := by
  cases i with
  | zero => rw [cupI_coboundary_zero D hD, ha]; simp
  | succ i => rw [cupI_coboundary_succ D hD, ha]; simp [ZModModule.add_self]

theorem cupI_self_add (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S : SSet.{w}} {n m i : ℕ} (h : n+n = (m+1)+i)
    (a b : NormalizedCochain S n)
    (ha : normalizedCoboundary S n a = 0) (hb : normalizedCoboundary S n b = 0) :
    cupI D h (a+b) (a+b) =
      cupI D h a a + cupI D h b b +
        normalizedCoboundary S m (cupI D (i := i+1) (by omega) a b) := by
  rw [cupI_coboundary_succ D hD, ha, hb]
  simp only [cupI_zero_left, cupI_zero_right, zero_add]
  rw [cupI_add_left, cupI_add_right, cupI_add_right]
  abel

theorem cupI_self_boundary (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {S : SSet.{w}} {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i)
    (c : NormalizedCochain S n) :
    ∃ b : NormalizedCochain S m,
      normalizedCoboundary S m b =
        cupI D h (normalizedCoboundary S n c) (normalizedCoboundary S n c) := by
  cases i with
  | zero =>
    refine ⟨cupI D (i := 0) (by omega) c (normalizedCoboundary S n c), ?_⟩
    rw [cupI_coboundary_zero D hD]
    simp
  | succ i =>
    refine ⟨cupI D (i := i+1) (by omega) c (normalizedCoboundary S n c) +
      cupI D (i := i) (by omega) c c, ?_⟩
    rw [map_add, cupI_coboundary_succ D hD]
    simp only [normalizedCoboundary_squared, cupI_zero_right, add_zero]
    have hcancel : normalizedCoboundary S m (cupI D (i := i) (by omega) c c) =
        cupI D (i := i) (by omega) (normalizedCoboundary S n c) c +
        cupI D (i := i) (by omega) c (normalizedCoboundary S n c) := by
      cases i with
      | zero => exact cupI_coboundary_zero D hD _ _ _
      | succ i =>
        rw [cupI_coboundary_succ D hD, ZModModule.add_self, add_zero]
    rw [hcancel]
    let t := cupI D (i := i) (m := m+1) (by omega) c (normalizedCoboundary S n c) +
      cupI D (i := i) (m := m+1) (by omega) (normalizedCoboundary S n c) c
    calc
      _ = _ + (t + t) := by dsimp only [t]; abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

open P202Specs.CupProduct (Cochain delta pullback)
open P202Specs.SingularChains (chainMap boundary)

private abbrev S₀ (X : TopCat.{w}) := singular X

private def restrictNormalized {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X n) :
    NormalizedCochain (S₀ X) n :=
  a.comp ((inclusion (S₀ X)).f n).hom

private def extendNormalized {X : TopCat.{w}} {n : ℕ} (a : NormalizedCochain (S₀ X) n) :
    Cochain F₂ X n :=
  a.comp ((projection (S₀ X)).f n).hom

private theorem restrict_delta {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X n) :
    restrictNormalized (delta F₂ X n a) =
      normalizedCoboundary (S₀ X) n (restrictNormalized a) := by
  apply LinearMap.ext
  intro x
  exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((inclusion (S₀ X)).comm (n+1) n)) x)

private theorem extend_delta {X : TopCat.{w}} {n : ℕ} (a : NormalizedCochain (S₀ X) n) :
    delta F₂ X n (extendNormalized a) =
      extendNormalized (normalizedCoboundary (S₀ X) n a) := by
  apply LinearMap.ext
  intro x
  exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((projection (S₀ X)).comm (n+1) n).symm) x)

private theorem restrict_pullback {X Y : TopCat.{w}} (f : X ⟶ Y) {n : ℕ} (a : Cochain F₂ Y n) :
    restrictNormalized (pullback F₂ f n a) =
      (restrictNormalized a).comp ((normalizedMap (TopCat.toSSet.map f)).f n).hom := by
  let F := Functor.whiskerRight (TopCat.toSSet.map f)
    (P202Specs.SingularChains.finsuppFunctor F₂ F₂)
  apply LinearMap.ext
  intro x
  exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun g => g.f n) ((inclusionOfMooreComplex _).naturality F).symm)) x)

private theorem extend_pullback {X Y : TopCat.{w}} (f : X ⟶ Y) {n : ℕ}
    (a : NormalizedCochain (S₀ Y) n) :
    pullback F₂ f n (extendNormalized a) =
      extendNormalized (a.comp ((normalizedMap (TopCat.toSSet.map f)).f n).hom) := by
  let F := Functor.whiskerRight (TopCat.toSSet.map f)
    (P202Specs.SingularChains.finsuppFunctor F₂ F₂)
  apply LinearMap.ext
  intro x
  exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun g => g.f n) (PInftyToNormalizedMooreComplex_naturality F))) x)

/-- Evaluation of the normalized diagonal on singular cochains, transported
by the inclusion and projection of the Moore complex. -/
def singularCupI (D : ∀ i, Operation.{w} i) {X : TopCat.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a : Cochain F₂ X p) (b : Cochain F₂ X q) : Cochain F₂ X m :=
  extendNormalized (cupI D h (restrictNormalized a) (restrictNormalized b))

@[simp] theorem singularCupI_zero_left (D : ∀ i, Operation.{w} i) {X : TopCat.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (b : Cochain F₂ X q) : singularCupI D h (0 : Cochain F₂ X p) b = 0 := by
  simp [singularCupI, restrictNormalized, extendNormalized]

@[simp] theorem singularCupI_zero_right (D : ∀ i, Operation.{w} i) {X : TopCat.{w}} {p q m i : ℕ}
    (h : p+q = m+i) (a : Cochain F₂ X p) : singularCupI D h a (0 : Cochain F₂ X q) = 0 := by
  simp [singularCupI, restrictNormalized, extendNormalized]

theorem singularCupI_natural (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X Y : TopCat.{w}} (f : X ⟶ Y) {p q m i : ℕ} (h : p+q = m+i)
    (a : Cochain F₂ Y p) (b : Cochain F₂ Y q) :
    pullback F₂ f m (singularCupI D h a b) =
      singularCupI D h (pullback F₂ f p a) (pullback F₂ f q b) := by
  unfold singularCupI
  rw [extend_pullback, cupI_natural D hD, restrict_pullback, restrict_pullback]

theorem squareCochain_closed (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X : TopCat.{w}} {n j : ℕ} (a : Cochain F₂ X n) (ha : delta F₂ X n a = 0) :
    delta F₂ X (n+j) (squareCochain D X n j a) = 0 := by
  by_cases hj : j ≤ n
  · rw [squareCochain, dite_eq_left hj]
    change delta F₂ X (n+j) (extendNormalized (cupI D (i := n-j) (by omega)
      (restrictNormalized a) (restrictNormalized a))) = 0
    rw [extend_delta, cupI_self_closed D hD]
    · simp [extendNormalized]
    · rw [← restrict_delta, ha]
      rfl
  · rw [squareCochain, dite_eq_right hj, map_zero]

theorem squareCochain_natural (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n j : ℕ) (a : Cochain F₂ Y n) :
    pullback F₂ f (n+j) (squareCochain D Y n j a) =
      squareCochain D X n j (pullback F₂ f n a) := by
  by_cases hj : j ≤ n
  · rw [squareCochain, dite_eq_left hj, squareCochain, dite_eq_left hj]
    exact singularCupI_natural D hD f (i := n-j) (by omega) a a
  · rw [squareCochain, dite_eq_right hj, squareCochain, dite_eq_right hj, map_zero]

@[simp] theorem squareCochain_zero (D : ∀ i, Operation.{w} i)
    (X : TopCat.{w}) (n j : ℕ) : squareCochain D X n j 0 = 0 := by
  by_cases hj : j ≤ n
  · rw [squareCochain, dite_eq_left hj]
    exact singularCupI_zero_left D (i := n-j) (m := n+j) (by omega) 0
  · rw [squareCochain, dite_eq_right hj]

theorem singularCupI_self_add (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X : TopCat.{w}} {n m i : ℕ} (h : n+n = (m+1)+i) (a b : Cochain F₂ X n)
    (ha : delta F₂ X n a = 0) (hb : delta F₂ X n b = 0) :
    singularCupI D h (a+b) (a+b) =
      singularCupI D h a a + singularCupI D h b b +
        delta F₂ X m (singularCupI D (i := i+1) (m := m) (by omega) a b) := by
  have ha' : normalizedCoboundary (S₀ X) n (restrictNormalized a) = 0 := by
    rw [← restrict_delta, ha]; rfl
  have hb' : normalizedCoboundary (S₀ X) n (restrictNormalized b) = 0 := by
    rw [← restrict_delta, hb]; rfl
  unfold singularCupI
  rw [extend_delta]
  change extendNormalized (cupI D h (restrictNormalized a + restrictNormalized b)
    (restrictNormalized a + restrictNormalized b)) = _
  rw [cupI_self_add D hD h _ _ ha' hb']
  rfl

/-- A primitive for the square of a coboundary. The additional term for
(i+1) cancels the two terms coming from the transposition. -/
def squarePrimitive (D : ∀ i, Operation.{w} i)
    {X : TopCat.{w}} {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i)
    (c : Cochain F₂ X n) : Cochain F₂ X m :=
  match i with
  | 0 => singularCupI D (i := 0) (by omega) c (delta F₂ X n c)
  | i+1 => singularCupI D (i := i+1) (by omega) c (delta F₂ X n c) +
    singularCupI D (i := i) (by omega) c c

theorem singularCupI_self_boundary (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X : TopCat.{w}} {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i)
    (c : Cochain F₂ X n) :
    delta F₂ X m (squarePrimitive D h c) =
      singularCupI D h (delta F₂ X n c) (delta F₂ X n c) := by
  have hnil (k : ℕ) (a : NormalizedCochain (S₀ X) k) :
      normalizedCoboundary (S₀ X) (k+1) (normalizedCoboundary (S₀ X) k a) = 0 :=
    normalizedCoboundary_squared a
  cases i with
  | zero =>
    unfold squarePrimitive singularCupI
    rw [restrict_delta, extend_delta, cupI_coboundary_zero D hD, hnil, cupI_zero_right, add_zero]
  | succ i =>
    unfold squarePrimitive singularCupI
    rw [restrict_delta, map_add, extend_delta, extend_delta, cupI_coboundary_succ D hD, hnil,
      cupI_zero_right, add_zero]
    have e : normalizedCoboundary (S₀ X) m (cupI D (i := i) (by omega)
        (restrictNormalized c) (restrictNormalized c)) =
      cupI D (i := i) (by omega) (normalizedCoboundary (S₀ X) n (restrictNormalized c))
        (restrictNormalized c) +
      cupI D (i := i) (by omega) (restrictNormalized c)
        (normalizedCoboundary (S₀ X) n (restrictNormalized c)) := by
      cases i with
      | zero => exact cupI_coboundary_zero D hD _ _ _
      | succ i => rw [cupI_coboundary_succ D hD, ZModModule.add_self, add_zero]
    rw [e]
    let t := extendNormalized (cupI D (i := i) (m := m+1) (by omega)
      (restrictNormalized c) (normalizedCoboundary (S₀ X) n (restrictNormalized c)) +
        cupI D (i := i) (m := m+1) (by omega)
          (normalizedCoboundary (S₀ X) n (restrictNormalized c)) (restrictNormalized c))
    calc
      _ = extendNormalized (cupI D h (normalizedCoboundary (S₀ X) n (restrictNormalized c))
          (normalizedCoboundary (S₀ X) n (restrictNormalized c))) + (t + t) := by
        dsimp only [t, extendNormalized]
        simp only [LinearMap.add_comp]
        abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement)
open HomologicalComplex

/-- Coordinates on a singular cochain complex in nonnegative degrees.
The image condition allows the same proof for absolute and relative complexes. -/
private structure CochainModel (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (K : CochainComplex (ModuleCat.{w} F₂) ℤ) where
  value : ∀ n : ℕ, K.X (n : ℤ) →ₗ[F₂] Cochain F₂ X n
  injective : ∀ n, Function.Injective (value n)
  differential : ∀ (n : ℕ) (a : K.X (n : ℤ)),
    value (n+1) (K.d (n : ℤ) ((n+1 : ℕ) : ℤ) a) = delta F₂ X n (value n a)
  cup_mem : ∀ {p q m i : ℕ} (h : p+q = m+i) (a : K.X (p : ℤ)) (b : K.X (q : ℤ)),
    singularCupI D h (value p a) (value q b) ∈ (value m).range

namespace CochainModel

variable {D : ∀ i, Operation.{w} i} {X : TopCat.{w}}
  {K : CochainComplex (ModuleCat.{w} F₂) ℤ}

abbrev classMap (K : CochainComplex (ModuleCat.{w} F₂) ℤ) (n : ℕ) :
    K.cycles (n : ℤ) →ₗ[F₂] K.homology (n : ℤ) := (K.homologyπ (n : ℤ)).hom

theorem classMap_surjective (K : CochainComplex (ModuleCat.{w} F₂) ℤ) (n : ℕ) :
    Function.Surjective (classMap K n) :=
  (ModuleCat.epi_iff_surjective (K.homologyπ (n : ℤ))).mp inferInstance

theorem classMap_succ_zero_iff (n : ℕ) (a : K.cycles ((n+1 : ℕ) : ℤ)) :
    classMap K (n+1) a = 0 ↔
    ∃ c : K.X (n : ℤ), K.d (n : ℤ) ((n+1 : ℕ) : ℤ) c = K.iCycles ((n+1 : ℕ) : ℤ) a := by
  change (K.sc ((n+1 : ℕ) : ℤ)).homologyπ a = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  have hp : ((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ) = (n : ℤ) :=
    ((ComplexShape.down ℤ).symm).prev_eq' (by simp)
  change (∃ x : K.X (((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ)),
    K.d _ ((n+1 : ℕ) : ℤ) x = _) ↔ _
  rw [hp]
  rfl

variable (M : CochainModel D X K)

def cycleValue (n : ℕ) : K.cycles (n : ℤ) →ₗ[F₂] Cochain F₂ X n :=
  (M.value n).comp (K.iCycles (n : ℤ)).hom

theorem cycleValue_injective (n : ℕ) : Function.Injective (M.cycleValue n) :=
  (M.injective n).comp ((ModuleCat.mono_iff_injective (K.iCycles (n : ℤ))).mp inferInstance)

theorem cycleValue_closed (n : ℕ) (a : K.cycles (n : ℤ)) :
    delta F₂ X n (M.cycleValue n a) = 0 := by
  change delta F₂ X n (M.value n (K.iCycles (n : ℤ) a)) = 0
  rw [← M.differential]
  have z := congrArg (fun f : K.cycles (n : ℤ) ⟶ K.X ((n+1 : ℕ) : ℤ) => f a)
    (K.iCycles_d (n : ℤ) ((n+1 : ℕ) : ℤ))
  change K.d (n : ℤ) ((n+1 : ℕ) : ℤ) (K.iCycles (n : ℤ) a) = 0 at z
  rw [z, map_zero]

theorem exists_cycle (n : ℕ) (c : Cochain F₂ X n) (hr : c ∈ (M.value n).range)
    (hc : delta F₂ X n c = 0) : ∃ a, M.cycleValue n a = c := by
  obtain ⟨v, rfl⟩ := hr
  have hv : K.d (n : ℤ) ((n+1 : ℕ) : ℤ) v = 0 := by
    apply M.injective (n+1)
    rw [M.differential, hc, map_zero]
  exact ⟨cycleOfElement F₂ K n v hv, by simp [cycleValue]⟩

theorem class_zero (n : ℕ) (a : K.cycles ((n+1 : ℕ) : ℤ))
    (c : Cochain F₂ X n) (hr : c ∈ (M.value n).range)
    (hc : M.cycleValue (n+1) a = delta F₂ X n c) : classMap K (n+1) a = 0 := by
  obtain ⟨v, rfl⟩ := hr
  apply (classMap_succ_zero_iff n a).2
  exact ⟨v, M.injective (n+1) ((M.differential n v).trans hc.symm)⟩

variable (hD : Coherent D)

include hD in
theorem cup_self_closed {n m i : ℕ} (h : n+n = m+i) (a : Cochain F₂ X n)
    (ha : delta F₂ X n a = 0) : delta F₂ X m (singularCupI D h a a) = 0 := by
  unfold singularCupI
  rw [extend_delta, cupI_self_closed D hD]
  · rfl
  · rw [← restrict_delta, ha]
    rfl

def squareCycle {n m i : ℕ} (h : n+n = m+i) (a : K.cycles (n : ℤ)) : K.cycles (m : ℤ) :=
  (M.exists_cycle m _ (M.cup_mem h _ _) (cup_self_closed hD h _ (M.cycleValue_closed n a))).choose

theorem squareCycle_value {n m i : ℕ} (h : n+n = m+i) (a : K.cycles (n : ℤ)) :
    M.cycleValue m (M.squareCycle hD h a) = singularCupI D h (M.cycleValue n a) (M.cycleValue n a) :=
  (M.exists_cycle m _ (M.cup_mem h _ _) (cup_self_closed hD h _ (M.cycleValue_closed n a))).choose_spec

theorem squareCycle_zero {n m i : ℕ} (h : n+n = m+i) : M.squareCycle hD h 0 = 0 := by
  apply M.cycleValue_injective m
  rw [M.squareCycle_value, map_zero, singularCupI_zero_left, map_zero]

def squareClassOnCycles {n m i : ℕ} (h : n+n = (m+1)+i) :
    K.cycles (n : ℤ) →ₗ[F₂] K.homology ((m+1 : ℕ) : ℤ) where
  toFun a := classMap K (m+1) (M.squareCycle hD h a)
  map_add' a b := by
    have z := M.class_zero m
      (M.squareCycle hD h (a+b) - (M.squareCycle hD h a + M.squareCycle hD h b))
      (singularCupI D (i := i+1) (by omega) (M.cycleValue n a) (M.cycleValue n b))
      (M.cup_mem (i := i+1) (by omega) _ _) (by
        simp only [map_sub, map_add, M.squareCycle_value]
        rw [singularCupI_self_add D hD h _ _ (M.cycleValue_closed n a) (M.cycleValue_closed n b)]
        abel)
    rw [map_sub, map_add, sub_eq_zero] at z
    exact z
  map_smul' r a := by
    fin_cases r
    · simp [M.squareCycle_zero]
      exact map_zero (classMap K (m+1))
    · simp

private theorem squarePrimitive_mem {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i)
    (c : K.X (n : ℤ)) : squarePrimitive D h (M.value n c) ∈ (M.value m).range := by
  cases i with
  | zero =>
    rw [squarePrimitive, ← M.differential]
    exact M.cup_mem _ _ _
  | succ i =>
    rw [squarePrimitive, ← M.differential]
    exact Submodule.add_mem _ (M.cup_mem _ _ _) (M.cup_mem _ _ _)

theorem squareClassOnCycles_ker {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i) :
    (classMap K (n+1)).ker ≤ (M.squareClassOnCycles hD h).ker := by
  intro a ha
  obtain ⟨c, hc⟩ := (classMap_succ_zero_iff n a).1 ha
  apply M.class_zero m _ (squarePrimitive D h (M.value n c)) (M.squarePrimitive_mem h c)
  rw [M.squareCycle_value, singularCupI_self_boundary D hD, ← M.differential, hc]
  rfl

def squarePositive {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i) :
    K.homology ((n+1 : ℕ) : ℤ) →ₗ[F₂] K.homology ((m+1 : ℕ) : ℤ) :=
  (classMap K (n+1)).liftOfSurjective (classMap_surjective K (n+1))
    ⟨M.squareClassOnCycles hD h, M.squareClassOnCycles_ker hD h⟩

theorem squarePositive_apply {n m i : ℕ} (h : (n+1)+(n+1) = (m+1)+i)
    (a : K.cycles ((n+1 : ℕ) : ℤ)) :
    M.squarePositive hD h (classMap K (n+1) a) = classMap K (m+1) (M.squareCycle hD h a) :=
  LinearMap.equivOfSurjective_apply _ _

def square (n j : ℕ) : K.homology (n : ℤ) →ₗ[F₂] K.homology ((n+j : ℕ) : ℤ) :=
  match n, j with
  | _, 0 => LinearMap.id
  | 0, _+1 => 0
  | n+1, j+1 =>
    if h : j+1 ≤ n+1 then M.squarePositive hD (i := n+1-(j+1)) (m := (n+1)+j) (by omega) else 0

theorem square_unstable (n j : ℕ) (h : n < j) : M.square hD n j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    cases n with
    | zero => rfl
    | succ n => simp [square, show ¬ j+1 ≤ n+1 by omega]

end CochainModel

open P202Specs.CohomologyPairs (ordinaryCochainsEquiv vanishingCochains quotientCochainsEquiv)
open P202Specs.SingularChains (reducedNonnegativeIso)
open P202.RelativeCupProduct (relativeValueLinear relativeValueLinear_d relativeValue_vanishes)
open Homology.Specs (Pair)

private abbrev Diagonal := HigherDiagonals.coherentDiagonal.{w}
private theorem diagonal_coherent : Coherent (Diagonal.{w}) :=
  HigherDiagonals.coherentDiagonal_coherent

private def absoluteModel (X : TopCat.{w}) : CochainModel Diagonal X (AComplex X) where
  value n := (ordinaryCochainsEquiv F₂ F₂ X n).toLinearMap
  injective n := (ordinaryCochainsEquiv F₂ F₂ X n).injective
  differential n a := P202.CupProduct.ordinaryCochainsEquiv_d F₂ X n a
  cup_mem _ _ _ := (ordinaryCochainsEquiv F₂ F₂ X _).surjective _

private theorem relativeValue_range (P : Pair.{w}) (n : ℕ) (a : Cochain F₂ P.space n) :
    a ∈ (relativeValueLinear F₂ P n).range ↔ a ∈ vanishingCochains F₂ F₂ P n := by
  constructor
  · rintro ⟨b, rfl⟩
    exact relativeValue_vanishes F₂ P n b
  · intro h
    obtain ⟨e, he⟩ := P202.CohomologyPairs.quotient_vanishing F₂ F₂ P n
    let b := e.symm ⟨a, h⟩
    refine ⟨(quotientCochainsEquiv F₂ F₂ P n).symm b, ?_⟩
    apply LinearMap.ext
    intro c
    rw [← show quotientCochainsEquiv F₂ F₂ P n ((quotientCochainsEquiv F₂ F₂ P n).symm b)
      (Submodule.Quotient.mk c) = relativeValueLinear F₂ P n
        ((quotientCochainsEquiv F₂ F₂ P n).symm b) c from
      P202.CohomologyPairs.quotient_identification F₂ F₂ P n _ c]
    rw [LinearEquiv.apply_symm_apply, ← he]
    simp [b]

private theorem relativeValue_injective (P : Pair.{w}) (n : ℕ) :
    Function.Injective (relativeValueLinear F₂ P n) := by
  intro a b hab
  apply (quotientCochainsEquiv F₂ F₂ P n).injective
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [P202.CohomologyPairs.quotient_identification F₂ F₂ P n,
    P202.CohomologyPairs.quotient_identification F₂ F₂ P n]
  exact congrArg (fun f : Cochain F₂ P.space n => f x) hab

private def relativeModel (P : Pair.{w}) : CochainModel Diagonal P.space (RComplex P) where
  value n := relativeValueLinear F₂ P n
  injective n := relativeValue_injective P n
  differential n a := relativeValueLinear_d F₂ P n a
  cup_mem {p q m i} h a b := by
    apply (relativeValue_range P m _).2
    change pullback F₂ P.inclusion m (singularCupI Diagonal h _ _) = 0
    rw [singularCupI_natural Diagonal diagonal_coherent]
    have ha : pullback F₂ P.inclusion p (relativeValueLinear F₂ P p a) = 0 :=
      relativeValue_vanishes F₂ P p a
    rw [ha, singularCupI_zero_left]

private def reducedValueEquiv (X : TopCat.{w}) (n : ℕ) :
    (UComplex X).X (n : ℤ) ≃ₗ[F₂] Cochain F₂ X n :=
  LinearEquiv.arrowCongr (reducedNonnegativeIso F₂ F₂ X n).toLinearEquiv
    (LinearEquiv.refl F₂ F₂)

private def reducedModel (X : TopCat.{w}) : CochainModel Diagonal X (UComplex X) where
  value n := (reducedValueEquiv X n).toLinearMap
  injective n := (reducedValueEquiv X n).injective
  differential n a := by
    have eqn := P202.SingularChains.reduced_boundary F₂ F₂ X n
    rw [← Category.assoc] at eqn
    have hr := ((reducedNonnegativeIso F₂ F₂ X n).eq_comp_inv).2 eqn
    apply LinearMap.ext
    intro c
    exact congrArg (show (P202Specs.SingularChains.reducedComplex F₂ F₂ X).X (n : ℤ) →ₗ[F₂] F₂
      from a) (congrArg (fun f => f c) hr)
  cup_mem h a b := (reducedValueEquiv X _).surjective _

open scoped DoldKan

private theorem homotopyPToId_natural {A : Type w} [Category A] [Preadditive A]
    {X Y : SimplicialObject A} (f : X ⟶ Y) (q n : ℕ) :
    f.app (op ⦋n⦌) ≫ (homotopyPToId Y q).hom n (n+1) =
      (homotopyPToId X q).hom n (n+1) ≫ f.app (op ⦋n+1⦌) := by
  induction q with
  | zero => simp [homotopyPToId, Homotopy.refl]
  | succ q ih =>
    simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
      Homotopy.add_hom, Homotopy.compLeft_hom, Homotopy.nullHomotopy'_hom,
      homotopyHσToZero, ComplexShape.down_Rel, dite_true, zero_add, add_zero,
      CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
      ← Category.assoc, ih, P_f_naturality]
    simp only [Category.assoc, ← hσ'_naturality q n (n+1) rfl f]

private def normalizedValue {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X n) : Cochain F₂ X n :=
  extendNormalized (restrictNormalized a)

private def normalizationPrimitive {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X (n+1)) :
    Cochain F₂ X n :=
  a.comp ((homotopyPInftyToId (freeChains (S₀ X))).hom n (n+1)).hom

private theorem normalizationPrimitive_natural {X Y : TopCat.{w}} (f : X ⟶ Y) {n : ℕ}
    (a : Cochain F₂ Y (n+1)) :
    pullback F₂ f n (normalizationPrimitive a) =
      normalizationPrimitive (pullback F₂ f (n+1) a) := by
  let F := Functor.whiskerRight (TopCat.toSSet.map f)
    (P202Specs.SingularChains.finsuppFunctor F₂ F₂)
  have e := homotopyPToId_natural F (n+1+1) n
  apply LinearMap.ext
  intro c
  exact congrArg a (congrArg (fun f => f c) e)

private theorem normalizationPrimitive_mem (P : Pair.{w}) (n : ℕ)
    (a : (RComplex P).X ((n+1 : ℕ) : ℤ)) :
    normalizationPrimitive (relativeValueLinear F₂ P (n+1) a) ∈
      (relativeValueLinear F₂ P n).range := by
  apply (relativeValue_range P n _).2
  change pullback F₂ P.inclusion n (normalizationPrimitive _) = 0
  rw [normalizationPrimitive_natural]
  have ha : pullback F₂ P.inclusion (n+1) (relativeValueLinear F₂ P (n+1) a) = 0 :=
    relativeValue_vanishes F₂ P (n+1) a
  rw [ha]
  simp [normalizationPrimitive]

private theorem normalizedValue_deg_zero {X : TopCat.{w}} (a : Cochain F₂ X 0) :
    normalizedValue a = a := by
  have e := congrArg (fun f => f.f 0)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains (S₀ X)))
  rw [PInfty_f_0] at e
  apply LinearMap.ext
  intro c
  exact congrArg a (congrArg (fun f => f c) e)

private theorem normalizedValue_add_self {X : TopCat.{w}} {n : ℕ}
    (a : Cochain F₂ X (n+1)) (ha : delta F₂ X (n+1) a = 0) :
    normalizedValue a + a = delta F₂ X n (normalizationPrimitive a) := by
  let H := homotopyPInftyToId (freeChains (S₀ X))
  have eh := H.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eh
  have ep := congrArg (fun f => f.f (n+1))
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains (S₀ X)))
  rw [← ep] at eh
  apply LinearMap.ext
  intro c
  change (raw (S₀ X)).X (n+1) at c
  have e := congrArg (fun f => a (ModuleCat.Hom.hom f c)) eh
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, HomologicalComplex.id_f, map_add] at e
  change normalizedValue a c = a ((H.hom n (n+1)) (boundary F₂ F₂ X n c)) +
    a (boundary F₂ F₂ X (n+1) ((H.hom (n+1) (n+2)) c)) + a c at e
  have z := LinearMap.congr_fun ha ((H.hom (n+1) (n+2)) c)
  change a (boundary F₂ F₂ X (n+1) ((H.hom (n+1) (n+2)) c)) = 0 at z
  rw [z, add_zero] at e
  change normalizedValue a c + a c = _
  rw [e, add_assoc, ZModModule.add_self, add_zero]
  rfl

private theorem squareCochain_index_zero (X : TopCat.{w}) (n : ℕ) (a : Cochain F₂ X n) :
    squareCochain Diagonal X n 0 a = normalizedValue a := by
  rw [squareCochain, dite_eq_left (Nat.zero_le n)]
  change singularCupI Diagonal (i := n) (m := n) rfl a a = normalizedValue a
  apply Finsupp.lhom_ext
  intro s t
  have ht : Finsupp.single s t = t • Finsupp.single s 1 := by simp
  rw [ht, map_smul, map_smul]
  congr 1
  change evalTensor (restrictNormalized a) (restrictNormalized a)
    (Diagonal n (S₀ X) n (chainClass (S₀ X) s) ⟨(n,n), rfl⟩) =
      restrictNormalized a (chainClass (S₀ X) s)
  rw [HigherDiagonals.coherentDiagonal_top, evalTensor_tmul]
  generalize restrictNormalized a (chainClass (S₀ X) s) = b
  fin_cases b <;> decide

namespace CochainModel

variable {X Y : TopCat.{w}} {K L : CochainComplex (ModuleCat.{w} F₂) ℤ}
  (M : CochainModel Diagonal X K) (N : CochainModel Diagonal Y L)

theorem square_represents
    (hmem : ∀ (n : ℕ) (a : K.X ((n+1 : ℕ) : ℤ)),
      normalizationPrimitive (M.value (n+1) a) ∈ (M.value n).range)
    (n j : ℕ) (a : K.cycles (n : ℤ)) :
    ∃ b : K.cycles ((n+j : ℕ) : ℤ),
      M.cycleValue (n+j) b = squareCochain Diagonal X n j (M.cycleValue n a) ∧
      M.square diagonal_coherent n j (classMap K n a) = classMap K (n+j) b := by
  by_cases hj : j ≤ n
  · cases j with
    | zero =>
      rw [squareCochain_index_zero]
      cases n with
      | zero => exact ⟨a, (normalizedValue_deg_zero _).symm, rfl⟩
      | succ n =>
        have hr : normalizedValue (M.cycleValue (n+1) a) ∈ (M.value (n+1)).range := by
          rw [← squareCochain_index_zero]
          rw [squareCochain, dite_eq_left (Nat.zero_le _)]
          exact M.cup_mem (i := n+1) (m := n+1) rfl _ _
        have hc := squareCochain_closed Diagonal diagonal_coherent (j := 0) _ (M.cycleValue_closed (n+1) a)
        rw [squareCochain_index_zero] at hc
        obtain ⟨b, hb⟩ := M.exists_cycle (n+1) _ hr hc
        refine ⟨b, hb, ?_⟩
        have e := M.class_zero n (b+a) (normalizationPrimitive (M.cycleValue (n+1) a))
          (hmem n _) (by
            rw [map_add, hb]
            exact normalizedValue_add_self _ (M.cycleValue_closed (n+1) a))
        have en : -(classMap K (n+1) a) = classMap K (n+1) a :=
          (neg_eq_iff_add_eq_zero).2 (ZModModule.add_self _)
        change classMap K (n+1) a = classMap K (n+1) b
        apply Eq.symm
        apply sub_eq_zero.mp
        simpa only [map_add, sub_eq_add_neg, en] using e
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        let b := M.squareCycle diagonal_coherent
          (i := (n+1)-(j+1)) (m := (n+1)+j+1) (by omega) a
        refine ⟨b, ?_, ?_⟩
        · rw [squareCochain, dite_eq_left hj, squareCycle_value]
          rfl
        · rw [square, dite_eq_left hj]
          exact M.squarePositive_apply diagonal_coherent (n := n) (m := (n+1)+j)
            (i := (n+1)-(j+1)) (by omega) a
  · refine ⟨0, ?_, ?_⟩
    · rw [squareCochain, dite_eq_right hj, map_zero]
    · rw [M.square_unstable diagonal_coherent n j (by omega), LinearMap.zero_apply]
      exact (map_zero (classMap K (n+j))).symm

theorem square_natural (f : X ⟶ Y) (g : L ⟶ K)
    (hv : ∀ (n : ℕ) (a : L.cycles (n : ℤ)),
      M.cycleValue n (cyclesMap g (n : ℤ) a) = pullback F₂ f n (N.cycleValue n a))
    (n j : ℕ) (x : L.homology (n : ℤ)) :
    M.square diagonal_coherent n j (homologyMap g (n : ℤ) x) =
      homologyMap g ((n+j : ℕ) : ℤ) (N.square diagonal_coherent n j x) := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hj : j+1 ≤ n
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨a, rfl⟩ := classMap_surjective L (n+1) x
        have he (k : ℕ) (a : L.cycles (k : ℤ)) :
            homologyMap g (k : ℤ) (classMap L k a) =
              classMap K k (cyclesMap g (k : ℤ) a) :=
          congrArg (fun u => u a) (homologyπ_naturality g (k : ℤ))
        rw [he, square, square, dite_eq_left hj, dite_eq_left hj]
        let h : (n+1)+(n+1) = ((n+1)+j+1)+((n+1)-(j+1)) := by omega
        refine (M.squarePositive_apply diagonal_coherent h (cyclesMap g ((n+1 : ℕ) : ℤ) a)).trans ?_
        refine _root_.Eq.trans ?_ (congrArg (fun b => homologyMap g ((n+1+(j+1) : ℕ) : ℤ) b)
          (N.squarePositive_apply diagonal_coherent h a).symm)
        refine _root_.Eq.trans ?_ (he ((n+1)+j+1) (N.squareCycle diagonal_coherent h a)).symm
        apply congrArg (classMap K ((n+1)+j+1))
        apply M.cycleValue_injective
        rw [squareCycle_value, hv, hv, squareCycle_value, singularCupI_natural Diagonal diagonal_coherent]
    · rw [M.square_unstable diagonal_coherent n (j+1) (by omega),
        N.square_unstable diagonal_coherent n (j+1) (by omega)]
      exact (map_zero (homologyMap g ((n+(j+1) : ℕ) : ℤ)).hom).symm

end CochainModel

private theorem reduced_cycle_pullback {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (a : (UComplex Y).cycles (n : ℤ)) :
    (reducedModel X).cycleValue n (cyclesMap ((Homology.Specs.reducedCochains F₂).map f.op) _ a) =
      pullback F₂ f n ((reducedModel Y).cycleValue n a) := by
  open P202Specs.SingularChains in
  have e : (reducedNonnegativeIso F₂ F₂ X n).inv ≫ ((reducedFunctor F₂ F₂).map f).f (n : ℤ) =
      (chainMap F₂ F₂ f).f n ≫ (reducedNonnegativeIso F₂ F₂ Y n).inv := by
    change (reducedNonnegativeIso F₂ F₂ X n).inv ≫
      (HomologicalComplex.extendMap (augmentedShiftedMap F₂ F₂ f) (degreeEmbedding (-1))).f (n : ℤ) = _
    rw [HomologicalComplex.extendMap_f _ _
      (show (degreeEmbedding (-1)).f (n+1) = (n : ℤ) by change (-1 : ℤ) + ((n+1 : ℕ) : ℤ) = n; omega)]
    simp [reducedNonnegativeIso, augmentedShiftedMap]
  let g := (Homology.Specs.reducedCochains F₂).map f.op
  have eqn := congrArg (fun u => u a) (cyclesMap_i g (n : ℤ))
  change (UComplex X).iCycles (n : ℤ) (cyclesMap g (n : ℤ) a) =
    g.f (n : ℤ) ((UComplex Y).iCycles (n : ℤ) a) at eqn
  unfold CochainModel.cycleValue
  simp only [LinearMap.comp_apply]
  rw [eqn]
  apply LinearMap.ext
  intro c
  exact congrArg (show (P202Specs.SingularChains.reducedComplex F₂ F₂ Y).X (n : ℤ) →ₗ[F₂] F₂
    from (UComplex Y).iCycles (n : ℤ) a) (congrArg (fun u => u c) e)

def absoluteSquare : AbsoluteFamily.{w} :=
  fun X => (absoluteModel X).square diagonal_coherent

def relativeSquare : RelativeFamily.{w} :=
  fun P => (relativeModel P).square diagonal_coherent

def reducedSquare : ReducedFamily.{w} :=
  fun X => (reducedModel X).square diagonal_coherent

private theorem absolute_represents (X : TopCat.{w}) (n j : ℕ) (a : (AComplex X).cycles (n : ℤ)) :
    ∃ b : (AComplex X).cycles ((n+j : ℕ) : ℤ),
      P202Specs.CupProduct.cocycleValue F₂ X (n+j) b =
        squareCochain Diagonal X n j (P202Specs.CupProduct.cocycleValue F₂ X n a) ∧
      absoluteSquare X n j ((AComplex X).homologyπ (n : ℤ) a) =
        (AComplex X).homologyπ ((n+j : ℕ) : ℤ) b :=
  (absoluteModel X).square_represents
    (fun n _ => (ordinaryCochainsEquiv F₂ F₂ X n).surjective _) n j a

private theorem relative_represents (P : Pair.{w}) (n j : ℕ) (a : (RComplex P).cycles (n : ℤ)) :
    ∃ b : (RComplex P).cycles ((n+j : ℕ) : ℤ),
      P202Specs.RelativeCupProduct.relativeCocycleValue F₂ P (n+j) b =
        squareCochain Diagonal P.space n j (P202Specs.RelativeCupProduct.relativeCocycleValue F₂ P n a) ∧
      relativeSquare P n j ((RComplex P).homologyπ (n : ℤ) a) =
        (RComplex P).homologyπ ((n+j : ℕ) : ℤ) b :=
  (relativeModel P).square_represents (normalizationPrimitive_mem P) n j a

private theorem reduced_represents (X : TopCat.{w}) (n j : ℕ) (a : (UComplex X).cycles (n : ℤ)) :
    ∃ b : (UComplex X).cycles ((n+j : ℕ) : ℤ),
      reducedCocycleValue X (n+j) b = squareCochain Diagonal X n j (reducedCocycleValue X n a) ∧
      reducedSquare X n j ((UComplex X).homologyπ (n : ℤ) a) =
        (UComplex X).homologyπ ((n+j : ℕ) : ℤ) b :=
  (reducedModel X).square_represents (fun n _ => (reducedValueEquiv X n).surjective _) n j a


open P202Specs.CupProduct (castCochain)
private abbrev rawCup := P202Specs.CupProduct.cup F₂

private theorem singularCupI_zero_index (X : TopCat.{w}) (p q : ℕ)
    (a : Cochain F₂ X p) (b : Cochain F₂ X q) :
    singularCupI Diagonal (p := p) (q := q) (m := p+q) (i := 0) rfl a b =
      rawCup X p q (normalizedValue a) (normalizedValue b) := by
  apply LinearMap.ext
  intro c
  have h := HigherDiagonals.singularAlexanderWhitney (Diagonal 0)
    HigherDiagonals.higherDiagonal_zero_isAlexanderWhitney X (p+q)
  have e := LinearMap.congr_fun h c
  change Diagonal 0 (S₀ X) (p+q) (((projection (S₀ X)).f (p+q)).hom c) =
    totalProjection X (p+q) (P202Specs.CupProduct.chainDiagonal F₂ X (p+q) c) at e
  change evalTensor (restrictNormalized a) (restrictNormalized b)
    (Diagonal 0 (S₀ X) (p+q) (((projection (S₀ X)).f (p+q)).hom c) ⟨(p,q),rfl⟩) = _
  rw [e, P202.CupProduct.cup_diagonal]
  exact evalTensor_map (restrictNormalized a) (restrictNormalized b) _ _ _

private theorem squareCochain_top (X : TopCat.{w}) (n : ℕ) (a : Cochain F₂ X n) :
    squareCochain Diagonal X n n a = rawCup X n n (normalizedValue a) (normalizedValue a) := by
  rw [squareCochain, dite_eq_left (Nat.le_refl _)]
  change singularCupI Diagonal (i := n-n) (m := n+n) _ a a = _
  have h : n-n = 0 := Nat.sub_self n
  convert singularCupI_zero_index X n n a a using 2

private theorem normalizedValue_closed {X : TopCat.{w}} {n : ℕ}
    (a : Cochain F₂ X n) (ha : delta F₂ X n a = 0) : delta F₂ X n (normalizedValue a) = 0 := by
  unfold normalizedValue
  rw [extend_delta, ← restrict_delta, ha]
  rfl

private theorem castCochain_delta {X : TopCat.{w}} {m n : ℕ} (h : m = n) (a : Cochain F₂ X m) :
    delta F₂ X n (castCochain F₂ h a) =
      castCochain F₂ (congrArg (·+1) h) (delta F₂ X m a) := by
  subst n
  rfl

private theorem zsmul_sign {G : Type*} [AddCommGroup G] [Module F₂ G]
    (n : ℕ) (v : G) : (-1 : ℤ)^n • v = v := by
  have e : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, e, one_pow, one_smul]

private def topPrimitive {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X (n+1)) :
    Cochain F₂ X ((n+1)+n) :=
  castCochain F₂ (by omega) (rawCup X n (n+1) (normalizationPrimitive a) a) +
    rawCup X (n+1) n (normalizedValue a) (normalizationPrimitive a)

private theorem topPrimitive_delta {X : TopCat.{w}} {n : ℕ} (a : Cochain F₂ X (n+1))
    (ha : delta F₂ X (n+1) a = 0) :
    delta F₂ X ((n+1)+n) (topPrimitive a) =
      squareCochain Diagonal X (n+1) (n+1) a + rawCup X (n+1) (n+1) a a := by
  have hL := P202.CupProduct.cup_boundary_left F₂ X n (n+1) (normalizationPrimitive a) a ha
  have hR := P202.CupProduct.cup_boundary_right F₂ X (n+1) n (normalizedValue a)
    (normalizationPrimitive a) (normalizedValue_closed a ha)
  have hc {p q r : ℕ} (h : p = q) (e : q = r) (b : Cochain F₂ X p) :
      castCochain F₂ e (castCochain F₂ h b) = castCochain F₂ (h.trans e) b := by
    subst q r
    rfl
  rw [P202.CupProduct.castCochain_rfl, zsmul_sign] at hR
  unfold topPrimitive
  rw [map_add, castCochain_delta, ← hL, hc, P202.CupProduct.castCochain_rfl,
    ← hR, ← normalizedValue_add_self a ha, squareCochain_top, map_add, LinearMap.add_apply, map_add]
  let t := rawCup X (n+1) (n+1) (normalizedValue a) a
  calc
    _ = (rawCup X (n+1) (n+1) (normalizedValue a) (normalizedValue a) +
        rawCup X (n+1) (n+1) a a) + (t+t) := by dsimp only [t]; abel
    _ = _ := by rw [ZModModule.add_self, add_zero]

private theorem relative_rawCup_mem (P : Pair.{w}) {p q : ℕ}
    {a : Cochain F₂ P.space p} (ha : a ∈ (relativeValueLinear F₂ P p).range)
    (b : Cochain F₂ P.space q) :
    rawCup P.space p q a b ∈ (relativeValueLinear F₂ P (p+q)).range :=
  (relativeValue_range P _ _).2
    (P202.RelativeCupProduct.cup_vanishes_left F₂ P p q a b ((relativeValue_range P _ _).1 ha))

private theorem relative_topPrimitive_mem (P : Pair.{w}) (n : ℕ)
    (a : (RComplex P).cycles ((n+1 : ℕ) : ℤ)) :
    topPrimitive ((relativeModel P).cycleValue (n+1) a) ∈
      ((relativeModel P).value ((n+1)+n)).range := by
  let v := (relativeModel P).cycleValue (n+1) a
  have hr : v ∈ (relativeValueLinear F₂ P (n+1)).range := ⟨_, rfl⟩
  have hn : normalizationPrimitive v ∈ (relativeValueLinear F₂ P n).range :=
    normalizationPrimitive_mem P n _
  have hL := relative_rawCup_mem P hn v
  have hR := (relativeValue_range P ((n+1)+n) _).2
    (P202.RelativeCupProduct.cup_vanishes_right F₂ P (n+1) n (normalizedValue v)
      (normalizationPrimitive v) ((relativeValue_range P n _).1 hn))
  have hcast {p q : ℕ} (h : p = q) {b : Cochain F₂ P.space p}
      (hb : b ∈ (relativeValueLinear F₂ P p).range) :
      castCochain F₂ h b ∈ (relativeValueLinear F₂ P q).range := by
    subst q
    exact hb
  exact ((relativeValueLinear F₂ P ((n+1)+n)).range).add_mem (hcast (by omega) hL) hR

namespace CochainModel

variable {X : TopCat.{w}} {K : CochainComplex (ModuleCat.{w} F₂) ℤ}
  (M : CochainModel Diagonal X K)

theorem square_top
    (hrep : ∀ (n : ℕ) (a : K.cycles (n : ℤ)),
      ∃ b : K.cycles ((n+n : ℕ) : ℤ),
        M.cycleValue (n+n) b = squareCochain Diagonal X n n (M.cycleValue n a) ∧
        M.square diagonal_coherent n n (classMap K n a) = classMap K (n+n) b)
    (hcup : ∀ (n : ℕ) (a : K.cycles (n : ℤ)),
      rawCup X n n (M.cycleValue n a) (M.cycleValue n a) ∈ (M.value (n+n)).range)
    (hprim : ∀ (n : ℕ) (a : K.cycles ((n+1 : ℕ) : ℤ)),
      topPrimitive (M.cycleValue (n+1) a) ∈ (M.value ((n+1)+n)).range)
    (n : ℕ) (a : K.cycles (n : ℤ)) :
    ∃ b : K.cycles ((n+n : ℕ) : ℤ),
      M.cycleValue (n+n) b = rawCup X n n (M.cycleValue n a) (M.cycleValue n a) ∧
      M.square diagonal_coherent n n (classMap K n a) = classMap K (n+n) b := by
  obtain ⟨b, hb, hclass⟩ := hrep n a
  cases n with
  | zero =>
    rw [squareCochain_top, normalizedValue_deg_zero] at hb
    exact ⟨b, hb, hclass⟩
  | succ n =>
    have ha := M.cycleValue_closed (n+1) a
    obtain ⟨c, hc⟩ := M.exists_cycle ((n+1)+(n+1)) _ (hcup (n+1) a)
      (P202.CupProduct.cup_cocycle F₂ X (n+1) (n+1) _ _ ha ha)
    refine ⟨c, hc, hclass.trans ?_⟩
    have e := M.class_zero ((n+1)+n) (b+c) (topPrimitive (M.cycleValue (n+1) a))
      (hprim n a) (by
        rw [map_add]
        change M.cycleValue (n+1+(n+1)) b + M.cycleValue (n+1+(n+1)) c = _
        exact (congrArg₂ (·+·) hb hc).trans (topPrimitive_delta _ ha).symm)
    have ez : classMap K (n+1+(n+1)) b + classMap K (n+1+(n+1)) c = 0 := by
      change classMap K (n+1+(n+1)) (b+c) = 0 at e
      exact (map_add _ _ _).symm.trans e
    have en : -(classMap K (n+1+(n+1)) c) = classMap K (n+1+(n+1)) c :=
      (neg_eq_iff_add_eq_zero).2 (ZModModule.add_self _)
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, en] using ez

end CochainModel

theorem laws : Laws Diagonal absoluteSquare relativeSquare reducedSquare where
  absolute_represents := absolute_represents
  relative_represents := relative_represents
  reduced_represents := reduced_represents
  absolute_natural f n j a :=
    (absoluteModel _).square_natural (absoluteModel _) f
      ((Homology.Specs.cochains F₂).map f.op)
      (P202.CupProduct.cocycleValue_pullback F₂ f) n j a
  relative_natural f n j a :=
    (relativeModel _).square_natural (relativeModel _) f.map
      ((Homology.Specs.relativeCochains F₂).map f.op)
      (P202.RelativeCupProduct.relativeCocycleValue_pullback F₂ f) n j a
  reduced_natural f n j a :=
    (reducedModel _).square_natural (reducedModel _) f
      ((Homology.Specs.reducedCochains F₂).map f.op) (reduced_cycle_pullback f) n j a
  absolute_zero _ _ := rfl
  relative_zero _ _ := rfl
  reduced_zero _ _ := rfl
  absolute_top X n x := by
    obtain ⟨a, rfl⟩ := CochainModel.classMap_surjective (AComplex X) n x
    obtain ⟨b, hb, hclass⟩ := (absoluteModel X).square_top
      (fun n a => absolute_represents X n n a)
      (fun n _ => (ordinaryCochainsEquiv F₂ F₂ X (n+n)).surjective _)
      (fun n _ => (ordinaryCochainsEquiv F₂ F₂ X ((n+1)+n)).surjective _) n a
    change _ = P202.CupProduct.hCup F₂ X n n (P202.CupProduct.classMap F₂ X n a)
      (P202.CupProduct.classMap F₂ X n a)
    rw [P202.CupProduct.hCup_rep]
    refine hclass.trans (congrArg (CochainModel.classMap (AComplex X) (n+n)) ?_)
    apply (absoluteModel X).cycleValue_injective
    exact hb.trans (P202.CupProduct.cocycleValue_cycleCup F₂ X n n a a).symm
  relative_top P n a :=
    (relativeModel P).square_top (fun n a => relative_represents P n n a)
      (fun _ _ => relative_rawCup_mem P ⟨_, rfl⟩ _) (relative_topPrimitive_mem P) n a
  reduced_top X n a :=
    (reducedModel X).square_top (fun n a => reduced_represents X n n a)
      (fun n _ => (reducedValueEquiv X (n+n)).surjective _)
      (fun n _ => (reducedValueEquiv X ((n+1)+n)).surjective _) n a
  absolute_unstable X := (absoluteModel X).square_unstable diagonal_coherent
  relative_unstable P := (relativeModel P).square_unstable diagonal_coherent
  reduced_unstable X := (reducedModel X).square_unstable diagonal_coherent

theorem squares : Specs.Expected.squares.{w} :=
  ⟨Diagonal, absoluteSquare, relativeSquare, reducedSquare, diagonal_coherent,
    HigherDiagonals.higherDiagonal_zero_isAlexanderWhitney, laws⟩

end JointGeometry.Squares
