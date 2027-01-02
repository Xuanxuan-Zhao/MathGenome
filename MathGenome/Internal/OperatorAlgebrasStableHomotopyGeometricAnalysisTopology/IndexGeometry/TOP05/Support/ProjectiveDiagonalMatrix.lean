import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProjectiveDiagonalMatrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IntegralProjectiveMonomials
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProjectiveCellCharts

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveDiagonalMatrix
open P202.Cellular P202Specs.CellularChains P202Specs.CupProduct
open IncidenceSpec FinitePowersSpec IndexGeometry.TOP05.Multiplicative ProjectiveCellCharts
open IntegralProjectiveMonomials
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {r : ℕ} {n m : Exp r} {X Y : FinCW.{0}} {s : ℕ}

private lemma even (A : Chart n X) : EvenCells X := by
  intro t i
  rw [← A.degree t i, weight]
  omega

private lemma overshoot {a d : Exp r} (h : weight a = weight d) (ne : d ≠ a) :
    ∃ i, d i < a i := by
  by_contra! le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have lt : (∑ j, (a j : ℤ)) < ∑ j, (d j : ℤ) :=
    Finset.sum_lt_sum (fun j _ => Int.ofNat_le.mpr (le j))
      ⟨i,Finset.mem_univ _,Int.ofNat_lt.mpr (lt_of_le_of_ne (le i) (Ne.symm hi))⟩
  unfold weight at h
  omega

private lemma scale {α : Type} (L : (α →₀ ℤ) →ₗ[ℤ] ℤ) (i : α) (z : ℤ) :
    L (Finsupp.single i z) = z * L (Finsupp.single i 1) := by
  have e : Finsupp.single i z = z • Finsupp.single i (1 : ℤ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul,smul_eq_mul]

variable (D : Data) (E : Evaluation)

private def value (A : Chart n X) (a : Exp r) (h : weight a = (s : ℤ)) :=
  E.ev X (even A) s (D.mon (U := TopCat.of X.X) A.c a s h)

private lemma restrictValue (A : Chart n X) (B : Chart m Y) (le : n ≤ m)
    (a : Exp r) (h : weight a = (s : ℤ)) (i : Cell X.X s) :
    ∃ (j : Cell Y.X s) (u : ℤˣ), B.l s j = A.l s i ∧
      value D E A a h (Finsupp.single i 1) =
      (u : ℤ) * value D E B a h (Finsupp.single j 1) := by
  obtain ⟨f,hf,hc⟩ := inclusion A B le
  obtain ⟨j,hj,hbij⟩ := hc s i
  obtain ⟨u,hu⟩ := E.cell X Y f s i j hbij
  refine ⟨j,u,hj,?_⟩
  have nat := D.natural (TopCat.ofHom f.map) B.c A.c (fun t => by
    have e : (B.c t).comp f.map = A.c t := ContinuousMap.ext (hf t)
    exact e ▸ ContinuousMap.Homotopic.refl _ ) a s h
  unfold value
  rw [← nat,E.natural,hu,scale]

variable (models : Models) (hr : 0 < r)
include models hr

private lemma off (A : Chart n X) (a : Exp r) (h : weight a = (s : ℤ))
    (i : Cell X.X s) (ne : A.l s i ≠ a) :
    value D E A a h (Finsupp.single i 1) = 0 := by
  obtain ⟨t,ht⟩ := overshoot (h.trans (A.degree s i).symm) ne
  obtain ⟨Y,⟨B⟩⟩ := models hr (A.l s i)
  obtain ⟨j,hj⟩ := topCell B s (A.degree s i)
  obtain ⟨k,u,hk,e⟩ := restrictValue D E B A (A.bound s i) a h j
  have eq := A.inj s (hk.trans hj)
  subst k
  have vanish := D.vanish (U := TopCat.of Y.X) B.c a s h t _ ht
    ⟨fun z => B.e z t,(continuous_apply t).comp B.e.continuous⟩
    (ContinuousMap.ext (B.coord t))
  unfold value at *
  rw [vanish,map_zero,LinearMap.zero_apply] at e
  exact (mul_eq_zero.mp e.symm).resolve_left u.ne_zero

private lemma equalUnit {N : ℕ} (A : Chart (r := r) (fun _ => N) X)
    (i : Cell X.X s) :
    IsUnit (value D E A (A.l s i) (A.degree s i) (Finsupp.single i 1)) := by
  obtain ⟨e,he⟩ := equalStage A
  obtain ⟨x,hx⟩ := E.onto X (even A) s (Finsupp.lapply i)
  let d := value D E A (A.l s i) (A.degree s i) (Finsupp.single i 1)
  have span := D.span (U := TopCat.of X.X) A.c e he s
  have mem : x ∈ (⊤ : Submodule ℤ (Coh X s)) := Submodule.mem_top
  rw [← span] at mem
  have div : d ∣ E.ev X (even A) s x (Finsupp.single i 1) := by
    clear hx
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,h,_,rfl⟩ := hy
      by_cases eq : A.l s i = a
      · subst a
        exact dvd_refl d
      · change d ∣ value D E A a h (Finsupp.single i 1)
        rw [off D E models hr A a h i eq]
        exact dvd_zero _
    | zero => rw [map_zero,LinearMap.zero_apply]; exact dvd_zero _
    | add y z _ _ iy iz =>
      rw [map_add,LinearMap.add_apply]
      exact dvd_add iy iz
    | smul c y _ iy =>
      rw [(E.ev X (even A) s).map_smul c y,LinearMap.smul_apply,smul_eq_mul]
      exact dvd_mul_of_dvd_right iy _
  rw [hx,Finsupp.lapply_apply,Finsupp.single_eq_same] at div
  exact isUnit_of_dvd_one div

private lemma unitValue (A : Chart n X) (i : Cell X.X s) :
    IsUnit (value D E A (A.l s i) (A.degree s i) (Finsupp.single i 1)) := by
  let N := ∑ t, n t
  obtain ⟨Y,⟨B⟩⟩ := models hr (fun _ => N)
  have le : n ≤ fun _ => N := fun t =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  obtain ⟨j,u,hj,h⟩ := restrictValue D E A B le _ (A.degree s i) i
  rw [h]
  apply u.isUnit.mul
  suffices ∀ (a : Exp r) (h : weight a = (s : ℤ)), B.l s j = a →
      IsUnit (value D E B a h (Finsupp.single j 1)) from this _ _ hj
  rintro a h rfl
  exact equalUnit D E models hr B j

private lemma coordinate (A : Chart n X) (i : Cell X.X s) :
    ∃ u : ℤˣ, ∀ z : Vec X s,
      value D E A (A.l s i) (A.degree s i) z = (u : ℤ) * z i := by
  obtain ⟨u,hu⟩ := unitValue D E models hr A i
  refine ⟨u,?_⟩
  have eq : value D E A (A.l s i) (A.degree s i) =
      (u : ℤ) • (Finsupp.lapply i : Vec X s →ₗ[ℤ] ℤ) := by
    apply Finsupp.lhom_ext
    intro j z
    rw [scale,LinearMap.smul_apply,smul_eq_mul,Finsupp.lapply_apply]
    by_cases e : j = i
    · subst j
      rw [Finsupp.single_eq_same,hu,mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e),
        off D E models hr A _ _ j (fun h => e (A.inj s h)),mul_zero,mul_zero]
  intro z
  rw [eq]
  rfl

private lemma onBasis (A : Chart n X) (a : Exp r) (h : weight a = (s : ℤ)) (ha : a ≤ n) :
    ∃ u : ℤˣ, ∀ k : Cell X.X s, value D E A a h (Finsupp.single k 1) =
      if A.l s k = a then (u : ℤ) else 0 := by
  obtain ⟨Y,⟨B⟩⟩ := models hr a
  obtain ⟨j,hj⟩ := topCell B s h
  obtain ⟨f,_,hc⟩ := inclusion B A ha
  obtain ⟨i,hi,_⟩ := hc s j
  have eq := hi.trans hj
  subst a
  obtain ⟨u,hu⟩ := unitValue D E models hr A i
  refine ⟨u,fun k => ?_⟩
  split
  next e =>
    obtain rfl := A.inj s e
    exact hu.symm
  next e => exact off D E models hr A _ _ k e

omit models hr in
private lemma pairHom (A : Chart n X) (δ : Diagonal X) (t : Fin (r+r)) :
    ((pairCoord A δ t).comp δ.f.map).Homotopic (Fin.append A.c A.c t) := by
  refine ((ContinuousMap.Homotopic.refl (pairCoord A δ t)).comp δ.hom).trans ?_
  have aux : ∀ {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
      {f g : C(U,V)}, f = g → f.Homotopic g := by
    rintro U V _ _ f g rfl
    exact .refl _
  apply aux
  apply ContinuousMap.ext
  intro x
  change pairCoord A δ t (δ.e.symm (x,x)) = Fin.append A.c A.c t x
  refine Fin.addCases ?_ ?_ t
  · intro j
    simp [pairCoord,Fin.append_left]
  · intro j
    unfold pairCoord
    rw [Fin.append_right,Fin.append_right]
    change A.c j (δ.e (δ.e.symm (x,x))).2 = A.c j x
    rw [δ.e.apply_symm_apply]

omit models hr in
theorem matrix_law : law := by
  intro models E r hr n X A δ rect p i j b hb a ha
  obtain ⟨D⟩ := exists_data
  obtain ⟨B,hc,hl⟩ := rectangles A δ rect
  have lab := hl _ b _ _ i j hb
  have deg : weight a = ((p+2 : ℕ) : ℤ) := by
    have add : ∀ d e : Exp r, weight (d+e) = weight d + weight e := by
      intro d e
      simp [weight,Finset.sum_add_distrib,mul_add]
    unfold a
    rw [add,A.degree,A.degree]
    omega
  obtain ⟨u,hu⟩ := onBasis D E models hr A a deg ha
  obtain ⟨v,hv⟩ := coordinate D E models (by omega : 0 < r+r) B b
  have fold : hPullback ℤ (TopCat.ofHom δ.f.map) (p+2 : ℕ)
      (D.mon (U := TopCat.of δ.W.X) B.c (B.l _ b) (p+2) (B.degree _ b)) =
      D.mon (U := TopCat.of X.X) A.c a (p+2) deg := by
    have h : weight (Fin.append (A.l 2 i) (A.l p j)) = ((p+2 : ℕ) : ℤ) :=
      lab ▸ B.degree _ b
    have eq := D.diagonal (TopCat.ofHom δ.f.map) B.c A.c
      (by rw [hc]; exact pairHom A δ) (A.l 2 i) (A.l p j) (p+2) h deg
    revert h
    rw [← lab]
    intro h eq
    exact eq
  refine ⟨v⁻¹ * u,fun k => ?_⟩
  have e := E.natural X δ.W (even A) (even B) δ.f (p+2)
    (D.mon (U := TopCat.of δ.W.X) B.c (B.l _ b) (p+2) (B.degree _ b)) (Finsupp.single k 1)
  rw [fold] at e
  unfold value at hu hv
  rw [hu,hv] at e
  rw [← v.inv_mul_cancel_left (matrix X δ.W δ.f (p+2) (Finsupp.single k 1) b),← e]
  split <;> simp
end IndexGeometry.TOP05.ProjectiveDiagonalMatrix
