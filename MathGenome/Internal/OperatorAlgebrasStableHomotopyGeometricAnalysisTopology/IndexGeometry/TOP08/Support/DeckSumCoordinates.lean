import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckSumCoordinates
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

namespace IndexGeometry.TOP08.DeckSum

open Finsupp
local notation "Λ[" G "]" => MonoidAlgebra ℤ G
local notation "C[" G "," A "]" => (A →₀ Λ[G])

theorem linearize {G : Type*} [Group G] {A : Type*} {T : Type*}
    (F : C[G,A] →+ C[G,T]) :
    (∀ (g : G) x, F (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • F x) →
    ∃ L : C[G,A] →ₗ[Λ[G]] C[G,T], ∀ x, L x = F x := by
  intro h
  have hs : ∀ (r : Λ[G]) x, F (r • x) = r • F x := by
    intro r x
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | smul n a ha => rw [smul_assoc, map_zsmul, ha, smul_assoc]
  exact ⟨{ F with map_smul' := hs }, fun _ => rfl⟩

theorem one {G : Type*} [Group G] {A : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T) :
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    Function.Bijective i →
    ∃ e : C[G,A] ≃ₗ[Λ[G]] C[G,T],
      ∀ y, e y = I y := by
  intro h hi bij
  obtain ⟨L, hL⟩ := linearize I h
  let e : C[G,A] ≃ₗ[Λ[G]] C[G,T] := Finsupp.domLCongr (Equiv.ofBijective i bij)
  have he : e.toLinearMap = L := by
    apply Finsupp.lhom_ext
    intro a r
    have ht : e.toLinearMap (single a 1) = L (single a 1) := by
      rw [hL, hi]
      exact Finsupp.domLCongr_single (Equiv.ofBijective i bij) a 1
    have hr : single a r = r • (single a 1 : C[G,A]) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, ht]
  exact ⟨e, fun y => (LinearMap.congr_fun he y).trans (hL y)⟩

private theorem combine {G : Type*} [Group G] {A : Type*} {B : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T)
    (P : C[G,B] →+ C[G,T]) (j : B → T) :
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    (∀ (g : G) x, P (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • P x) →
    (∀ x, P (single x 1) = single (j x) 1) →
    ∃ L : C[G,A ⊕ B] →ₗ[Λ[G]] C[G,T],
      (∀ a, L (single a 1) = single (Sum.elim i j a) 1) ∧
      ∀ y x, L ((sumFinsuppLEquivProdFinsupp Λ[G]).symm (y,x)) = I y + P x := by
  intro hI hi hP hj
  obtain ⟨M,hM⟩ := linearize I hI
  obtain ⟨N,hN⟩ := linearize P hP
  let e : C[G,A ⊕ B] ≃ₗ[Λ[G]] C[G,A] × C[G,B] := sumFinsuppLEquivProdFinsupp Λ[G]
  refine ⟨(M.coprod N).comp e.toLinearMap, ?_, ?_⟩
  · intro a
    change M (e _).1 + N (e _).2 = _
    cases a with
    | inl a =>
      have h : e (single (Sum.inl a) 1) = (single a 1, 0) := by
        classical
        apply Prod.ext <;> ext t <;> simp [e, single_apply]
      rw [h]
      simp [hM, hi]
    | inr a =>
      have h : e (single (Sum.inr a) 1) = (0, single a 1) := by
        classical
        apply Prod.ext <;> ext t <;> simp [e, single_apply]
      rw [h]
      simp [hN, hj]
  · intro y x
    change M (e (e.symm (y,x))).1 + N (e (e.symm (y,x))).2 = _
    rw [e.apply_symm_apply, hM, hN]

theorem two {G : Type*} [Group G] {A : Type*} {B : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T)
    (P : C[G,B] →+ C[G,T]) (j : B → T) :
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    (∀ (g : G) x, P (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • P x) →
    (∀ x, P (single x 1) = single (j x) 1) →
    Function.Bijective (Sum.elim i j) →
    ∃ e : (C[G,A] × C[G,B]) ≃ₗ[Λ[G]] C[G,T],
      ∀ y x, e (y, x) = I y + P x := by
  intro hI hi hP hj bij
  obtain ⟨L,hL,h⟩ := combine I i P j hI hi hP hj
  obtain ⟨e,he⟩ := one L.toAddMonoidHom (Sum.elim i j)
    (fun g x => L.map_smul _ _) hL bij
  exact ⟨(sumFinsuppLEquivProdFinsupp Λ[G]).symm.trans e,
    fun y x => (he _).trans (h y x)⟩

theorem four {G : Type*} [Group G] {A : Type*} {B : Type*} {D : Type*} {E : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T)
    (P : C[G,B] →+ C[G,T]) (j : B → T)
    (J : C[G,D] →+ C[G,T]) (k : D → T)
    (V : C[G,E] →+ C[G,T]) (l : E → T) :
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    (∀ (g : G) x, P (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • P x) →
    (∀ x, P (single x 1) = single (j x) 1) →
    (∀ (g : G) x, J (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • J x) →
    (∀ x, J (single x 1) = single (k x) 1) →
    (∀ (g : G) x, V (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • V x) →
    (∀ x, V (single x 1) = single (l x) 1) →
    Function.Bijective (Sum.elim (Sum.elim i j) (Sum.elim k l)) →
    ∃ e : ((C[G,A] × C[G,B]) × (C[G,D] × C[G,E])) ≃ₗ[Λ[G]] C[G,T],
      ∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v := by
  intro hI hi hP hj hJ hk hV hl bij
  obtain ⟨L,hL,h⟩ := combine I i P j hI hi hP hj
  obtain ⟨M,hM,h'⟩ := combine J k V l hJ hk hV hl
  obtain ⟨e,he⟩ := two L.toAddMonoidHom (Sum.elim i j) M.toAddMonoidHom (Sum.elim k l)
    (fun g x => L.map_smul _ _) hL (fun g x => M.map_smul _ _) hM bij
  let a : (C[G,A] × C[G,B]) ≃ₗ[Λ[G]] C[G,A ⊕ B] := (sumFinsuppLEquivProdFinsupp Λ[G]).symm
  let b : (C[G,D] × C[G,E]) ≃ₗ[Λ[G]] C[G,D ⊕ E] := (sumFinsuppLEquivProdFinsupp Λ[G]).symm
  refine ⟨(a.prodCongr b).trans e, ?_⟩
  intro y x z v
  change e (a (y,x), b (z,v)) = _
  rw [he]
  change L (a (y,x)) + M (b (z,v)) = _
  unfold a b
  rw [h, h', add_assoc (I y + P x)]

theorem coneBoundary {G : Type*} [Group G] {Y : Type*} {X : Type*} {U : Type*} {B : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (P₀ : C[G,B] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dX : C[G,X] →+ C[G,B])
    (e : (C[G,Y] × C[G,X]) ≃ₗ[Λ[G]] C[G,T])
    (q : (C[G,U] × C[G,B]) ≃ₗ[Λ[G]] C[G,S]) :
    (∀ y x, e (y, x) = I y + P x) →
    (∀ y x, q (y, x) = I₀ y + P₀ x) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x) - P₀ (dX x)) →
    ∀ y x, q.symm (δ (e (y, x))) = (dY y + f x, -dX x) := by
  intro he hq hI hP y x
  apply q.injective
  rw [q.apply_symm_apply, he, hq]
  simp only [map_add, map_neg, hI, hP]
  abel

theorem coneFirst {G : Type*} [Group G] {Y : Type*} {X : Type*} {U : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (e : (C[G,Y] × C[G,X]) ≃ₗ[Λ[G]] C[G,T])
    (q : C[G,U] ≃ₗ[Λ[G]] C[G,S]) :
    (∀ y x, e (y, x) = I y + P x) →
    (∀ y, q y = I₀ y) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x)) →
    ∀ y x, q.symm (δ (e (y, x))) = dY y + f x := by
  intro he hq hI hP y x
  apply q.injective
  rw [q.apply_symm_apply, he, hq]
  simp only [map_add, hI, hP]

theorem doubleBoundary {G : Type*} [Group G] {Y : Type*} {X : Type*} {Z : Type*} {U : Type*} {B : Type*} {W : Type*} {H : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (J : C[G,Z] →+ C[G,T])
    (V : C[G,U] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (P₀ : C[G,B] →+ C[G,S])
    (J₀ : C[G,W] →+ C[G,S])
    (V₀ : C[G,H] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dX : C[G,X] →+ C[G,B])
    (dZ : C[G,Z] →+ C[G,W])
    (g : C[G,U] →+ C[G,W])
    (dU : C[G,U] →+ C[G,H])
    (e : ((C[G,Y] × C[G,X]) × (C[G,Z] × C[G,U])) ≃ₗ[Λ[G]] C[G,T])
    (q : ((C[G,U] × C[G,B]) × (C[G,W] × C[G,H])) ≃ₗ[Λ[G]] C[G,S]) :
    (∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v) →
    (∀ y x z v, q ((y, x), (z, v)) = I₀ y + P₀ x + J₀ z + V₀ v) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x) - P₀ (dX x)) →
    (∀ z, δ (J z) = J₀ (dZ z)) →
    (∀ v, δ (V v) = J₀ (g v) - I₀ v - V₀ (dU v)) →
    ∀ y x z v, q.symm (δ (e ((y, x), (z, v)))) = ((dY y + f x - v, -dX x), (dZ z + g v, -dU v)) := by
  intro he hq hI hP hJ hV y x z v
  apply q.injective
  rw [q.apply_symm_apply, he, hq]
  simp only [map_add, map_neg, map_sub, hI, hP, hJ, hV]
  abel

theorem doubleFirst {G : Type*} [Group G] {Y : Type*} {X : Type*} {Z : Type*} {U : Type*} {W : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (J : C[G,Z] →+ C[G,T])
    (V : C[G,U] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (J₀ : C[G,W] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dZ : C[G,Z] →+ C[G,W])
    (g : C[G,U] →+ C[G,W])
    (e : ((C[G,Y] × C[G,X]) × (C[G,Z] × C[G,U])) ≃ₗ[Λ[G]] C[G,T])
    (q : (C[G,U] × C[G,W]) ≃ₗ[Λ[G]] C[G,S]) :
    (∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v) →
    (∀ y z, q (y, z) = I₀ y + J₀ z) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x)) →
    (∀ z, δ (J z) = J₀ (dZ z)) →
    (∀ v, δ (V v) = J₀ (g v) - I₀ v) →
    ∀ y x z v, q.symm (δ (e ((y, x), (z, v)))) = (dY y + f x - v, dZ z + g v) := by
  intro he hq hI hP hJ hV y x z v
  apply q.injective
  rw [q.apply_symm_apply, he, hq]
  simp only [map_add, map_sub, hI, hP, hJ, hV]
  abel

end IndexGeometry.TOP08.DeckSum
