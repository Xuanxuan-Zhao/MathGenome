import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.MinimalKanRealizationLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.PartitionOfUnity

/-! Simplicial transport in fiberwise minimal Kan fibrations. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial Topology unitInterval
open SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.MinimalKanRealizationLifting

open SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The endpoint at vertex zero. -/
private abbrev startVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 1

/-- The endpoint at vertex one. -/
private abbrev endVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 0

private abbrev collapseEdge : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.σ 0

private theorem edgeLift {M B : SSet.{u}} (p : M ⟶ B) [Fibration p]
    (i : Fin 2) (e : Δ[1] ⟶ B) (x : Δ[0] ⟶ M)
    (hx : x ≫ p = stdSimplex.δ i ≫ e) :
    ∃ l : Δ[1] ⟶ M, stdSimplex.δ i ≫ l = x ∧ l ≫ p = e := by
  let j := i.rev
  let f : ∀ (k : Fin 2) (_ : k ≠ j), (Δ[0] : SSet.{u}) ⟶ M := fun _ _ => x
  have hf : horn.IsCompatible f := by simp
  obtain ⟨l, hl, hp⟩ := hf.exists_lift p e (by
    intro k hk
    have : k = i := by
      clear * - hk
      revert i k
      decide
    subst k
    exact hx)
  exact ⟨l, hl i (by exact (show ∀ i : Fin 2, i ≠ i.rev by decide) i), hp⟩

private theorem δ₂_σ₀ :
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 =
      collapseEdge ≫ startVertex := by
  exact stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)

private theorem δ₀_σ₁ :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
      collapseEdge ≫ endVertex := by
  exact stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)

private theorem δ₁_σ₀ :
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))

private theorem δ₀_σ₀ :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))

private theorem δ₁_σ₁ :
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))

private theorem δ₂_σ₁ :
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))

/-- When vertical edges have equal endpoints, two edges over a common edge
with the same final endpoint also have the same initial endpoint. -/
private theorem edgeLift_start_unique {M B : SSet.{u}} (p : M ⟶ B) [Fibration p]
    (rigid : ∀ (e : Δ[1] ⟶ M) (v : Δ[0] ⟶ B),
      e ≫ p = collapseEdge ≫ v → startVertex ≫ e = endVertex ≫ e)
    (e : Δ[1] ⟶ B) (x y : Δ[1] ⟶ M) (hx : x ≫ p = e) (hy : y ≫ p = e)
    (hend : endVertex ≫ x = endVertex ≫ y) :
    startVertex ≫ x = startVertex ≫ y := by
  let f : ∀ (k : Fin 3) (_ : k ≠ 2), (Δ[1] : SSet.{u}) ⟶ M :=
    fun k _ => if k = 0 then y else x
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have h : j = 0 ∧ k = 1 := by clear * - hj hk hjk; revert j k; decide
    obtain ⟨rfl, rfl⟩ := h
    simp only [f, ite_eq_left, ite_false, (show (1 : Fin 3) ≠ 0 by decide)]
    rw [show (1 : Fin 3).pred (by decide) = (0 : Fin 2) by decide,
      show (0 : Fin 3).castPred (by decide) = (0 : Fin 2) by decide]
    exact hend.symm
  obtain ⟨T, hT, hTp⟩ := hf.exists_lift p (stdSimplex.σ 0 ≫ e) (by
    intro k hk
    fin_cases k
    · simpa [f, ← Category.assoc, δ₀_σ₀] using hy
    · simpa [f, ← Category.assoc, δ₁_σ₀] using hx
    · exact (hk rfl).elim)
  have h0 : stdSimplex.δ 0 ≫ T = y := by simpa only [f, ite_eq_left, ite_eq_right, ite_false, (show (1 : Fin 3) ≠ 0 by decide),
      (show (1 : Fin 3) ≠ 2 by decide)] using hT 0 (by decide)
  have h1 : stdSimplex.δ 1 ≫ T = x := by simpa only [f, ite_eq_left, ite_eq_right, ite_false, (show (1 : Fin 3) ≠ 0 by decide),
      (show (1 : Fin 3) ≠ 2 by decide)] using hT 1 (by decide)
  have hs := rigid (stdSimplex.δ 2 ≫ T) (startVertex ≫ e) (by
    rw [Category.assoc, hTp, ← Category.assoc, δ₂_σ₀, Category.assoc])
  have hleft : startVertex ≫ stdSimplex.δ 2 = startVertex ≫ stdSimplex.δ 1 :=
    CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hright : endVertex ≫ stdSimplex.δ 2 = startVertex ≫ stdSimplex.δ 0 :=
    CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  change startVertex ≫ stdSimplex.δ 2 ≫ T = endVertex ≫ stdSimplex.δ 2 ≫ T at hs
  rw [← Category.assoc, hleft, Category.assoc, h1, ← Category.assoc endVertex,
    hright, Category.assoc, h0] at hs
  exact hs

/-- The analogous uniqueness of the final endpoint of a lifted edge. -/
private theorem edgeLift_end_unique {M B : SSet.{u}} (p : M ⟶ B) [Fibration p]
    (rigid : ∀ (e : Δ[1] ⟶ M) (v : Δ[0] ⟶ B),
      e ≫ p = collapseEdge ≫ v → startVertex ≫ e = endVertex ≫ e)
    (e : Δ[1] ⟶ B) (x y : Δ[1] ⟶ M) (hx : x ≫ p = e) (hy : y ≫ p = e)
    (hstart : startVertex ≫ x = startVertex ≫ y) :
    endVertex ≫ x = endVertex ≫ y := by
  let f : ∀ (k : Fin 3) (_ : k ≠ 0), (Δ[1] : SSet.{u}) ⟶ M :=
    fun k _ => if k = 2 then x else y
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have h : j = 1 ∧ k = 2 := by clear * - hj hk hjk; revert j k; decide
    obtain ⟨rfl, rfl⟩ := h
    simp only [f, ite_eq_left, ite_false, (show (1 : Fin 3) ≠ 2 by decide)]
    rw [show (2 : Fin 3).pred (by decide) = (1 : Fin 2) by decide,
      show (1 : Fin 3).castPred (by decide) = (1 : Fin 2) by decide]
    exact hstart.symm
  obtain ⟨T, hT, hTp⟩ := hf.exists_lift p (stdSimplex.σ 1 ≫ e) (by
    intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · simpa [f, ← Category.assoc, δ₁_σ₁] using hy
    · simpa [f, ← Category.assoc, δ₂_σ₁] using hx)
  have h1 : stdSimplex.δ 1 ≫ T = y := by simpa only [f, ite_eq_left, ite_eq_right, ite_false, (show (1 : Fin 3) ≠ 0 by decide),
      (show (1 : Fin 3) ≠ 2 by decide)] using hT 1 (by decide)
  have h2 : stdSimplex.δ 2 ≫ T = x := by simpa only [f, ite_eq_left, ite_eq_right, ite_false, (show (1 : Fin 3) ≠ 0 by decide),
      (show (1 : Fin 3) ≠ 2 by decide)] using hT 2 (by decide)
  have hs := rigid (stdSimplex.δ 0 ≫ T) (endVertex ≫ e) (by
    rw [Category.assoc, hTp, ← Category.assoc, δ₀_σ₁, Category.assoc])
  have hleft : startVertex ≫ stdSimplex.δ 0 = endVertex ≫ stdSimplex.δ 2 :=
    (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
  have hright : endVertex ≫ stdSimplex.δ 0 = endVertex ≫ stdSimplex.δ 1 :=
    (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
  change startVertex ≫ stdSimplex.δ 0 ≫ T = endVertex ≫ stdSimplex.δ 0 ≫ T at hs
  rw [← Category.assoc, hleft, Category.assoc, h2, ← Category.assoc endVertex,
    hright, Category.assoc, h1] at hs
  exact hs

private abbrev FiberwiseMinimal {M B : SSet.{u}} (q : M ⟶ B) : Prop :=
  ∀ (n : ℕ) (H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M),
    H ≫ q = fst Δ[n] Δ[1] ≫ SSet.ι₀ ≫ H ≫ q →
    (∂Δ[n]).ι ▷ Δ[1] ≫ H =
      fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ (∂Δ[n]).ι ≫ SSet.ι₀ ≫ H →
    SSet.ι₀ ≫ H = SSet.ι₁ ≫ H

private def vertexSection (A : SSet.{u}) : A ⟶ A ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)

@[reassoc (attr := simp)]
private theorem vertexSection_fst (A : SSet.{u}) :
    vertexSection A ≫ fst A Δ[0] = 𝟙 A := rfl

@[reassoc (attr := simp)]
private theorem fst_vertexSection (A : SSet.{u}) :
    fst A Δ[0] ≫ vertexSection A = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply stdSimplex.isTerminalObj₀.hom_ext

@[reassoc (attr := simp)]
private theorem vertexSection_start (A : SSet.{u}) :
    vertexSection A ≫ A ◁ startVertex = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

@[reassoc (attr := simp)]
private theorem vertexSection_end (A : SSet.{u}) :
    vertexSection A ≫ A ◁ endVertex = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem whisker_collapse {A : SSet.{u}} :
    A ◁ collapseEdge = fst A Δ[1] ≫ vertexSection A := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply stdSimplex.isTerminalObj₀.hom_ext

private abbrev restrictionSquare {A D M B : SSet.{u}} (i : D ⟶ A) (q : M ⟶ B) :=
  Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q

/-- Combine the base prism and the prescribed lift on its side. -/
private def prismData {A D M B K : SSet.{u}} (i : D ⟶ A) (q : M ⟶ B)
    (P : A ⊗ K ⟶ B) (S : D ⊗ K ⟶ M) (h : S ≫ q = i ▷ K ≫ P) :
    K ⟶ (restrictionSquare i q).pt :=
  (restrictionSquare i q).isPullback.lift (curry S) (curry P) (by
    change curry S ≫ (ihom D).map q = curry P ≫ (pre i).app B
    rw [← curry_natural_right, curry_pre_app, h])

@[reassoc (attr := simp)]
private theorem prismData_fst {A D M B K : SSet.{u}} (i : D ⟶ A) (q : M ⟶ B)
    (P : A ⊗ K ⟶ B) (S : D ⊗ K ⟶ M) (h : S ≫ q = i ▷ K ≫ P) :
    prismData i q P S h ≫ (restrictionSquare i q).fst = curry S :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
private theorem prismData_snd {A D M B K : SSet.{u}} (i : D ⟶ A) (q : M ⟶ B)
    (P : A ⊗ K ⟶ B) (S : D ⊗ K ⟶ M) (h : S ≫ q = i ▷ K ≫ P) :
    prismData i q P S h ≫ (restrictionSquare i q).snd = curry P :=
  IsPullback.lift_snd _ _ _ _

/-- The restriction fibration has no edge between distinct vertices of a fiber. -/
private theorem restriction_rigid {M B : SSet.{u}} (q : M ⟶ B) (hm : FiberwiseMinimal q)
    (n : ℕ) (e : Δ[1] ⟶ (ihom (Δ[n] : SSet.{u})).obj M)
    (v : Δ[0] ⟶ (restrictionSquare (∂Δ[n]).ι q).pt)
    (h : e ≫ (restrictionSquare (∂Δ[n]).ι q).π = collapseEdge ≫ v) :
    startVertex ≫ e = endVertex ≫ e := by
  let A : SSet.{u} := Δ[n]
  let D : SSet.{u} := ∂Δ[n]
  let i : D ⟶ A := (∂Δ[n]).ι
  let r := restrictionSquare i q
  let H : A ⊗ Δ[1] ⟶ M := uncurry e
  have hbase : H ≫ q = A ◁ collapseEdge ≫ uncurry (v ≫ r.snd) := by
    have he := congrArg (fun f => f ≫ r.snd) h
    change (e ≫ r.π) ≫ r.snd = (collapseEdge ≫ v) ≫ r.snd at he
    rw [Category.assoc, r.π_snd, Category.assoc] at he
    change e ≫ (ihom A).map q = _ at he
    have hh := congrArg (fun f : Δ[1] ⟶ (ihom A).obj B => uncurry f) he
    rw [uncurry_natural_right, uncurry_natural_left] at hh
    exact hh
  have hside : i ▷ Δ[1] ≫ H = D ◁ collapseEdge ≫ uncurry (v ≫ r.fst) := by
    have he := congrArg (fun f => f ≫ r.fst) h
    change (e ≫ r.π) ≫ r.fst = (collapseEdge ≫ v) ≫ r.fst at he
    rw [Category.assoc, r.π_fst, Category.assoc] at he
    change e ≫ (pre i).app M = _ at he
    have hh := congrArg (fun f : Δ[1] ⟶ (ihom D).obj M => uncurry f) he
    rw [uncurry_pre_app, uncurry_natural_left] at hh
    exact hh
  have h₁ : H ≫ q = fst A Δ[1] ≫ SSet.ι₀ ≫ H ≫ q := by
    rw [hbase, whisker_collapse]
    simp
  have h₂ : i ▷ Δ[1] ≫ H = fst D Δ[1] ≫ i ≫ SSet.ι₀ ≫ H := by
    rw [← SSet.ι₀_comp_assoc, hside, whisker_collapse]
    simp
  have he := hm n H h₁ h₂
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  have hh := congrArg (fun f => fst A Δ[0] ≫ f) he
  change fst A Δ[0] ≫ SSet.ι₀ ≫ H = fst A Δ[0] ≫ SSet.ι₁ ≫ H at hh
  rw [← vertexSection_start_assoc A, ← vertexSection_end_assoc A] at hh
  have hfs := fst_vertexSection_assoc A (A ◁ startVertex ≫ H)
  have hfe := fst_vertexSection_assoc A (A ◁ endVertex ≫ H)
  exact hfs.symm.trans (hh.trans hfe)

private theorem vertexSection_natural {A D : SSet.{u}} (i : D ⟶ A) :
    vertexSection D ≫ i ▷ Δ[0] = i ≫ vertexSection A := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply stdSimplex.isTerminalObj₀.hom_ext

private theorem curry_start {A M : SSet.{u}} (H : A ⊗ Δ[1] ⟶ M) :
    startVertex ≫ curry H = curry (fst A Δ[0] ≫ SSet.ι₀ ≫ H) := by
  rw [← curry_natural_left, ← vertexSection_start_assoc A]
  exact congrArg curry (fst_vertexSection_assoc A (A ◁ startVertex ≫ H)).symm

private theorem curry_end {A M : SSet.{u}} (H : A ⊗ Δ[1] ⟶ M) :
    endVertex ≫ curry H = curry (fst A Δ[0] ≫ SSet.ι₁ ≫ H) := by
  rw [← curry_natural_left, ← vertexSection_end_assoc A]
  exact congrArg curry (fst_vertexSection_assoc A (A ◁ endVertex ≫ H)).symm

private theorem cancel_curry_fst {A M : SSet.{u}} {g h : A ⟶ M}
    (eq : curry (fst A Δ[0] ≫ g) = curry (fst A Δ[0] ≫ h)) : g = h := by
  have e := curry_injective eq
  have h' := congrArg (fun k : A ⊗ Δ[0] ⟶ M => vertexSection A ≫ k) e
  simpa only [vertexSection_fst_assoc] using h'

private theorem curry_prismData_eq_iff {A D M B K : SSet.{u}} (i : D ⟶ A) (q : M ⟶ B)
    (P : A ⊗ K ⟶ B) (S : D ⊗ K ⟶ M) (h : S ≫ q = i ▷ K ≫ P) (H : A ⊗ K ⟶ M) :
    curry H ≫ (restrictionSquare i q).π = prismData i q P S h ↔
      H ≫ q = P ∧ i ▷ K ≫ H = S := by
  let r := restrictionSquare i q
  have hs : (curry H ≫ r.π) ≫ r.fst = curry (i ▷ K ≫ H) := by
    rw [Category.assoc, r.π_fst]
    exact curry_pre_app i H
  have hp : (curry H ≫ r.π) ≫ r.snd = curry (H ≫ q) := by
    rw [Category.assoc, r.π_snd]
    exact (curry_natural_right H q).symm
  constructor
  · intro e
    refine ⟨curry_injective ?_, curry_injective ?_⟩
    · rw [← hp, e, prismData_snd]
    · rw [← hs, e, prismData_fst]
  · rintro ⟨e, f⟩
    apply r.hom_ext
    · rw [hs, f, prismData_fst]
    · rw [hp, e, prismData_snd]

private theorem prism_end_unique {M B : SSet.{u}} (q : M ⟶ B) [Fibration q]
    (hm : FiberwiseMinimal q) (n : ℕ) (P : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B)
    (H K : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M) (hH : H ≫ q = P) (hK : K ≫ q = P)
    (hs : (∂Δ[n]).ι ▷ Δ[1] ≫ H = (∂Δ[n]).ι ▷ Δ[1] ≫ K)
    (hv : SSet.ι₀ ≫ H = SSet.ι₀ ≫ K) : SSet.ι₁ ≫ H = SSet.ι₁ ≫ K := by
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (∂Δ[n]).ι
  let r := restrictionSquare i q
  have : Fibration r.π := fibration_pullbackObjObjπ r
  let S := i ▷ Δ[1] ≫ H
  have hS : S ≫ q = i ▷ Δ[1] ≫ P := by simp [S, hH]
  let e := prismData i q P S hS
  have eH : curry H ≫ r.π = e :=
    (curry_prismData_eq_iff i q P S hS H).2 ⟨hH, rfl⟩
  have eK : curry K ≫ r.π = e :=
    (curry_prismData_eq_iff i q P S hS K).2 ⟨hK, hs.symm⟩
  have he := edgeLift_end_unique r.π (restriction_rigid q hm n) e (curry H) (curry K) eH eK
    (by
      change startVertex ≫ curry H = startVertex ≫ curry K
      rw [curry_start, curry_start, hv])
  change endVertex ≫ curry H = endVertex ≫ curry K at he
  rw [curry_end, curry_end] at he
  exact cancel_curry_fst he

private theorem prism_start_unique {M B : SSet.{u}} (q : M ⟶ B) [Fibration q]
    (hm : FiberwiseMinimal q) (n : ℕ) (P : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B)
    (H K : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M) (hH : H ≫ q = P) (hK : K ≫ q = P)
    (hs : (∂Δ[n]).ι ▷ Δ[1] ≫ H = (∂Δ[n]).ι ▷ Δ[1] ≫ K)
    (hv : SSet.ι₁ ≫ H = SSet.ι₁ ≫ K) : SSet.ι₀ ≫ H = SSet.ι₀ ≫ K := by
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (∂Δ[n]).ι
  let r := restrictionSquare i q
  have : Fibration r.π := fibration_pullbackObjObjπ r
  let S := i ▷ Δ[1] ≫ H
  have hS : S ≫ q = i ▷ Δ[1] ≫ P := by simp [S, hH]
  let e := prismData i q P S hS
  have eH : curry H ≫ r.π = e :=
    (curry_prismData_eq_iff i q P S hS H).2 ⟨hH, rfl⟩
  have eK : curry K ≫ r.π = e :=
    (curry_prismData_eq_iff i q P S hS K).2 ⟨hK, hs.symm⟩
  have he := edgeLift_start_unique r.π (restriction_rigid q hm n) e (curry H) (curry K) eH eK
    (by
      change endVertex ≫ curry H = endVertex ≫ curry K
      rw [curry_end, curry_end, hv])
  change startVertex ≫ curry H = startVertex ≫ curry K at he
  rw [curry_start, curry_start] at he
  exact cancel_curry_fst he

/-- Fill a prism with a specified side and final face. -/
private theorem prismLiftFromEnd {A D M B : SSet.{u}} (i : D ⟶ A) [Mono i]
    (q : M ⟶ B) [Fibration q] (P : A ⊗ Δ[1] ⟶ B)
    (S : D ⊗ Δ[1] ⟶ M) (y : A ⟶ M)
    (hS : S ≫ q = i ▷ Δ[1] ≫ P) (hy : y ≫ q = SSet.ι₁ ≫ P)
    (hs : i ≫ y = SSet.ι₁ ≫ S) :
    ∃ H : A ⊗ Δ[1] ⟶ M, H ≫ q = P ∧ i ▷ Δ[1] ≫ H = S ∧ SSet.ι₁ ≫ H = y := by
  let r := restrictionSquare i q
  have : Fibration r.π := fibration_pullbackObjObjπ r
  let e := prismData i q P S hS
  let v := curry (fst A Δ[0] ≫ y)
  have hv : v ≫ r.π = endVertex ≫ e := by
    apply r.hom_ext
    · rw [Category.assoc, r.π_fst]
      change curry (fst A Δ[0] ≫ y) ≫ (pre i).app M =
        (endVertex ≫ e) ≫ (restrictionSquare i q).fst
      rw [curry_pre_app, whiskerRight_fst_assoc, hs, Category.assoc, prismData_fst,
        curry_end]
    · rw [Category.assoc, r.π_snd]
      change curry (fst A Δ[0] ≫ y) ≫ (ihom A).map q =
        (endVertex ≫ e) ≫ (restrictionSquare i q).snd
      rw [← curry_natural_right, Category.assoc, hy, Category.assoc, prismData_snd,
        curry_end]
  obtain ⟨L, hLv, hLe⟩ := edgeLift r.π 0 e v hv
  let H : A ⊗ Δ[1] ⟶ M := uncurry L
  have hH : curry H ≫ r.π = e := by simpa only [H, curry_uncurry] using hLe
  obtain ⟨hP, hi⟩ := (curry_prismData_eq_iff i q P S hS H).1 hH
  refine ⟨H, hP, hi, ?_⟩
  change endVertex ≫ L = v at hLv
  have hv' : endVertex ≫ curry H = curry (fst A Δ[0] ≫ y) := by
    simpa only [H, curry_uncurry] using hLv
  rw [curry_end] at hv'
  exact cancel_curry_fst hv'

/-- Fill a prism from its initial face, with no condition on the side. -/
private theorem prismLiftFromStart {A M B : SSet.{u}} (q : M ⟶ B) [Fibration q]
    (P : A ⊗ Δ[1] ⟶ B) (x : A ⟶ M) (hx : x ≫ q = SSet.ι₀ ≫ P) :
    ∃ H : A ⊗ Δ[1] ⟶ M, H ≫ q = P ∧ SSet.ι₀ ≫ H = x := by
  let v := curry (fst A Δ[0] ≫ x)
  have hv : v ≫ (ihom A).map q = startVertex ≫ curry P := by
    rw [← curry_natural_right, Category.assoc, hx, curry_start]
  obtain ⟨L, hLv, hLe⟩ := edgeLift ((ihom A).map q) 1 (curry P) v hv
  let H : A ⊗ Δ[1] ⟶ M := uncurry L
  refine ⟨H, ?_, ?_⟩
  · apply curry_injective
    simpa only [H, curry_natural_right, curry_uncurry] using hLe
  · change startVertex ≫ L = v at hLv
    have hv' : startVertex ≫ curry H = curry (fst A Δ[0] ≫ x) := by
      simpa only [H, curry_uncurry] using hLv
    rw [curry_start] at hv'
    exact cancel_curry_fst hv'

open TopologyModelSpec MinimalKanRealizationLiftingSpec

private theorem pullback_fst_fibration {A M B : SSet.{u}} (f : A ⟶ B) (q : M ⟶ B)
    [Fibration q] : Fibration (pullback.fst f q) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback f q).flip
    ((SSet.modelCategoryQuillen.fibration_iff q).mp inferInstance)

private theorem boundaryLiftOfSurjectivity {X Y : SSet.{u}} (t : X ⟶ Y) [Mono t]
    (n : ℕ) (y : Δ[n] ⟶ Y)
    (hs : ∀ m < n, Function.Surjective (fun x : (Δ[m] : SSet.{u}) ⟶ X => x ≫ t)) :
    ∃ z : (∂Δ[n] : SSet.{u}) ⟶ X, z ≫ t = (∂Δ[n]).ι ≫ y := by
  have hr : Subcomplex.range ((∂Δ[n]).ι ≫ y) ≤ Subcomplex.range t := by
    intro d _ h
    obtain ⟨⟨x, hx⟩, rfl⟩ := h
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
        Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff, Opposite.op_unop] at hx
      obtain ⟨i, ⟨z, rfl⟩⟩ := hx
      obtain ⟨w, hw⟩ := hs n (Nat.lt_succ_self n) (stdSimplex.δ i ≫ y)
      refine ⟨w.app d (stdSimplex.objEquiv.symm z), ?_⟩
      exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Y => f.app d (stdSimplex.objEquiv.symm z)) hw
  let s := Subcomplex.lift ((∂Δ[n]).ι ≫ y) hr
  refine ⟨s ≫ inv (Subcomplex.toRange t), ?_⟩
  calc
    (s ≫ inv (Subcomplex.toRange t)) ≫ t =
        s ≫ inv (Subcomplex.toRange t) ≫ Subcomplex.toRange t ≫ (Subcomplex.range t).ι := rfl
    _ = (∂Δ[n]).ι ≫ y := by
      rw [IsIso.inv_hom_id_assoc]
      exact Subcomplex.lift_ι _ _

/-- Homotopic maps pull a fiberwise minimal Kan fibration back to isomorphic
simplicial sets over the parameter. The transport is the final face of a
prism lifted from the initial pullback. -/
private theorem minimalTransport {A M B : SSet.{u}} (q : M ⟶ B) [Fibration q]
    (hm : FiberwiseMinimal q) (P : A ⊗ Δ[1] ⟶ B) :
    ∃ e : pullback (SSet.ι₀ ≫ P) q ≅ pullback (SSet.ι₁ ≫ P) q,
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  let p₀ : A ⟶ B := SSet.ι₀ ≫ P
  let p₁ : A ⟶ B := SSet.ι₁ ≫ P
  let X := pullback p₀ q
  let Y := pullback p₁ q
  let f : X ⟶ A := pullback.fst p₀ q
  let g : Y ⟶ A := pullback.fst p₁ q
  let x₀ : X ⟶ M := pullback.snd p₀ q
  let x₁ : Y ⟶ M := pullback.snd p₁ q
  obtain ⟨L, hL, h₀⟩ := prismLiftFromStart q (f ▷ Δ[1] ≫ P) x₀ (by
    rw [SSet.ι₀_comp_assoc]
    exact (pullback.condition (f := p₀) (g := q)).symm)
  let t : X ⟶ Y := pullback.lift f (SSet.ι₁ ≫ L) (by
    rw [Category.assoc, hL, SSet.ι₁_comp_assoc])
  have ht₁ : t ≫ g = f := pullback.lift_fst _ _ _
  have ht₂ : t ≫ x₁ = SSet.ι₁ ≫ L := pullback.lift_snd _ _ _
  have kinj (n : ℕ) : Function.Injective (fun x : (Δ[n] : SSet.{u}) ⟶ X => x ≫ t) := by
    induction n with
    | zero =>
      intro x y he
      have hp : x ≫ f = y ≫ f := by
        simpa only [Category.assoc, ht₁] using congrArg (fun u => u ≫ g) he
      have hh : SSet.ι₁ ≫ x ▷ Δ[1] ≫ L = SSet.ι₁ ≫ y ▷ Δ[1] ≫ L := by
        simpa only [Category.assoc, ht₂, SSet.ι₁_comp_assoc] using
          congrArg (fun u => u ≫ x₁) he
      have hz := prism_start_unique q hm 0 ((x ≫ f) ▷ Δ[1] ≫ P)
        (x ▷ Δ[1] ≫ L) (y ▷ Δ[1] ≫ L)
        (by rw [Category.assoc, hL, ← comp_whiskerRight_assoc])
        (by rw [Category.assoc, hL, ← comp_whiskerRight_assoc, hp])
        (by
          simp only [← comp_whiskerRight_assoc]
          rw [boundary.hom_ext₀ (f := (∂Δ[0]).ι ≫ x) (g := (∂Δ[0]).ι ≫ y)])
        hh
      exact pullback.hom_ext hp (show x ≫ x₀ = y ≫ x₀ by
        simpa only [SSet.ι₀_comp_assoc, h₀] using hz)
    | succ n ih =>
      intro x y he
      have hp : x ≫ f = y ≫ f := by
        simpa only [Category.assoc, ht₁] using congrArg (fun u => u ≫ g) he
      have hb : (∂Δ[n + 1]).ι ≫ x = (∂Δ[n + 1]).ι ≫ y := by
        apply boundary.hom_ext
        intro j
        simp only [boundary.ι_ι_assoc]
        exact ih (by simp [he])
      have hh : SSet.ι₁ ≫ x ▷ Δ[1] ≫ L = SSet.ι₁ ≫ y ▷ Δ[1] ≫ L := by
        simpa only [Category.assoc, ht₂, SSet.ι₁_comp_assoc] using
          congrArg (fun u => u ≫ x₁) he
      have hz := prism_start_unique q hm (n + 1) ((x ≫ f) ▷ Δ[1] ≫ P)
        (x ▷ Δ[1] ≫ L) (y ▷ Δ[1] ≫ L)
        (by rw [Category.assoc, hL, ← comp_whiskerRight_assoc])
        (by rw [Category.assoc, hL, ← comp_whiskerRight_assoc, hp])
        (by simp only [← comp_whiskerRight_assoc, hb]) hh
      exact pullback.hom_ext hp (show x ≫ x₀ = y ≫ x₀ by
        simpa only [SSet.ι₀_comp_assoc, h₀] using hz)
  have : Mono t := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    obtain ⟨m⟩ := m
    induction m using SimplexCategory.rec with
    | _ n =>
      apply (mono_iff_injective _).2
      intro a b h
      apply SSet.yonedaEquiv.symm.injective
      apply kinj n
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  have ksurj (n : ℕ) : Function.Surjective (fun x : (Δ[n] : SSet.{u}) ⟶ X => x ≫ t) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y
      let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (∂Δ[n]).ι
      obtain ⟨z, hz⟩ := boundaryLiftOfSurjectivity t n y ih
      have hzg : z ≫ f = i ≫ y ≫ g := by
        simpa only [Category.assoc, ht₁] using congrArg (fun k => k ≫ g) hz
      let P' := (y ≫ g) ▷ Δ[1] ≫ P
      let S := z ▷ Δ[1] ≫ L
      have hS : S ≫ q = i ▷ Δ[1] ≫ P' := by
        simp only [S, P', Category.assoc, hL, ← comp_whiskerRight_assoc, hzg]
      have hy : (y ≫ x₁) ≫ q = SSet.ι₁ ≫ P' := by
        dsimp only [P']
        rw [SSet.ι₁_comp_assoc]
        simp only [Category.assoc]
        exact congrArg (fun k => y ≫ k) (pullback.condition (f := p₁) (g := q)).symm
      have hyS : i ≫ y ≫ x₁ = SSet.ι₁ ≫ S := by
        simpa only [S, Category.assoc, ht₂, SSet.ι₁_comp_assoc] using
          (congrArg (fun k => k ≫ x₁) hz).symm
      obtain ⟨K, hK, hKi, hK₁⟩ := prismLiftFromEnd i q P' S (y ≫ x₁) hS hy hyS
      have hK₀ : (y ≫ g) ≫ p₀ = (SSet.ι₀ ≫ K) ≫ q := by
        rw [Category.assoc (SSet.ι₀) K q, hK]
        dsimp only [P']
        rw [SSet.ι₀_comp_assoc]
      let x : Δ[n] ⟶ X := pullback.lift (y ≫ g) (SSet.ι₀ ≫ K) hK₀
      have hxf : x ≫ f = y ≫ g := pullback.lift_fst _ _ _
      have hxx : x ≫ x₀ = SSet.ι₀ ≫ K := pullback.lift_snd _ _ _
      have hxi : i ≫ x = z := by
        apply pullback.hom_ext
        · change (i ≫ x) ≫ f = z ≫ f
          rw [Category.assoc, hxf, ← hzg]
        · change (i ≫ x) ≫ x₀ = z ≫ x₀
          rw [Category.assoc, hxx, ← SSet.ι₀_comp_assoc, hKi]
          dsimp only [S]
          rw [SSet.ι₀_comp_assoc, h₀]
      have hL' : (x ▷ Δ[1] ≫ L) ≫ q = P' := by
        simp only [Category.assoc, hL, ← comp_whiskerRight_assoc, hxf, P']
      have he := prism_end_unique q hm n P' (x ▷ Δ[1] ≫ L) K hL' hK
        (by
          change i ▷ Δ[1] ≫ x ▷ Δ[1] ≫ L = i ▷ Δ[1] ≫ K
          rw [← comp_whiskerRight_assoc, hxi, hKi])
        (by rw [SSet.ι₀_comp_assoc, h₀, hxx])
      refine ⟨x, pullback.hom_ext ?_ ?_⟩
      · change (x ≫ t) ≫ g = y ≫ g
        rw [Category.assoc, ht₁, hxf]
      · change (x ≫ t) ≫ x₁ = y ≫ x₁
        rw [Category.assoc, ht₂]
        simpa only [SSet.ι₁_comp_assoc, hK₁] using he
  have : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    apply (isIso_iff_bijective _).2
    refine ⟨injective_of_mono _, ?_⟩
    obtain ⟨m⟩ := m
    induction m using SimplexCategory.rec with
    | _ n =>
      intro y
      obtain ⟨x, hx⟩ := ksurj n (SSet.yonedaEquiv.symm y)
      exact ⟨SSet.yonedaEquiv x, by simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hx⟩
  exact ⟨asIso t, ht₁⟩

/-- Contract the standard simplex to vertex zero at the initial endpoint. -/
private def simplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun x => stdSimplex.objMk <|
    ⟨fun j => if stdSimplex.asOrderHom x.2 j = 0 then 0 else stdSimplex.asOrderHom x.1 j,
      fun j k hjk => by
        dsimp only
        by_cases hk : stdSimplex.asOrderHom x.2 k = 0
        · have hj : stdSimplex.asOrderHom x.2 j = 0 :=
            Fin.le_zero_iff.mp (hk ▸ (stdSimplex.asOrderHom x.2).monotone hjk)
          simp [hj, hk]
        · by_cases hj : stdSimplex.asOrderHom x.2 j = 0
          · simp [hj, hk]
          · simpa [hj, hk] using (stdSimplex.asOrderHom x.1).monotone hjk⟩
  naturality m k f := by
    rfl

private def initialVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private theorem simplexContraction_zero (n : ℕ) :
    SSet.ι₀ ≫ simplexContraction n =
      stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ initialVertex n := by
  ext m : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (if (0 : Fin 2) = 0 then (0 : Fin (n + 1)) else (stdSimplex.asOrderHom x) j) = 0
  simp

private theorem simplexContraction_one (n : ℕ) :
    SSet.ι₁ ≫ simplexContraction n = 𝟙 (Δ[n] : SSet.{u}) := by
  ext m : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (if (1 : Fin 2) = 0 then 0 else stdSimplex.asOrderHom x j) = stdSimplex.asOrderHom x j
  simp

/-- Pulling a constant base map back is the product with the vertex fiber. -/
private def pullbackConstantIso {A M B : SSet.{u}}
    (v : Δ[0] ⟶ B) (q : M ⟶ B) :
    A ⊗ pullback v q ≅ pullback (stdSimplex.isTerminalObj₀.from A ≫ v) q := by
  let a : A ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from A
  let F := pullback v q
  let X := pullback (a ≫ v) q
  have he (W : SSet.{u}) (b : W ⟶ A) (c : W ⟶ F) :
      b ≫ a = c ≫ pullback.fst v q := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hm : fst A F ≫ a ≫ v = (snd A F ≫ pullback.snd v q) ≫ q := by
    rw [← Category.assoc, he _ (fst A F) (snd A F), Category.assoc,
      pullback.condition, ← Category.assoc]
  let h : A ⊗ F ⟶ X := pullback.lift (fst A F) (snd A F ≫ pullback.snd v q) hm
  let k : X ⟶ F := pullback.lift (pullback.fst (a ≫ v) q ≫ a)
    (pullback.snd (a ≫ v) q) (by simpa only [Category.assoc] using
      (pullback.condition (f := a ≫ v) (g := q)))
  refine ⟨h, CartesianMonoidalCategory.lift (pullback.fst (a ≫ v) q) k, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp [h, F]
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · apply stdSimplex.isTerminalObj₀.hom_ext
      · simp [h, k, F]
  · apply pullback.hom_ext <;> simp [h, k, a, F]

/-- Every simplex pulls a minimal Kan fibration back to a simplicial
product, with the projection to the standard simplex. -/
private theorem minimalTrivializationOverSimplex {M B : SSet.{u}} (q : M ⟶ B) [Fibration q]
    (hm : FiberwiseMinimal q) (n : ℕ) (a : Δ[n] ⟶ B) :
    ∃ (F : SSet.{u}) (e : Δ[n] ⊗ F ≅ pullback a q),
      e.hom ≫ pullback.fst a q = fst Δ[n] F := by
  let v := initialVertex n ≫ a
  let c := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ v
  have h₀ : SSet.ι₀ ≫ simplexContraction n ≫ a = c := by
    rw [← Category.assoc, simplexContraction_zero, Category.assoc]
  have h₁ : SSet.ι₁ ≫ simplexContraction n ≫ a = a := by
    rw [← Category.assoc, simplexContraction_one, Category.id_comp]
  obtain ⟨e, he⟩ := minimalTransport q hm (simplexContraction n ≫ a)
  let e₀ := pullback.congrHom h₀.symm (rfl : q = q)
  let e₁ := pullback.congrHom h₁ (rfl : q = q)
  refine ⟨pullback v q, pullbackConstantIso v q ≪≫ e₀ ≪≫ e ≪≫ e₁, ?_⟩
  change (pullbackConstantIso v q).hom ≫ e₀.hom ≫ e.hom ≫ e₁.hom ≫ pullback.fst a q = _
  have hc : (pullbackConstantIso v q).hom ≫ pullback.fst c q = fst Δ[n] (pullback v q) :=
    pullback.lift_fst _ _ _
  simpa [e₀, e₁, Category.assoc, he] using hc

private theorem minimal_pullback {M A B : SSet.{u}} (f : A ⟶ B) (q : M ⟶ B)
    (hm : FiberwiseMinimal q) : FiberwiseMinimal (pullback.fst f q) := by
  intro n H hH hb
  have ha : SSet.ι₀ ≫ H ≫ pullback.fst f q = SSet.ι₁ ≫ H ≫ pullback.fst f q := by
    conv_rhs => rw [hH]
    simp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using ha
  · simp only [Category.assoc]
    apply hm n (H ≫ pullback.snd f q)
    · simpa only [Category.assoc, ← pullback.condition] using
        congrArg (fun k => k ≫ f) hH
    · simp only [← Category.assoc] at hb ⊢
      rw [hb]

/-- A continuous pair on a compact Hausdorff parameter space defines a
continuous family in the realized pullback by the canonical comparison. -/
private theorem liftToRealizedPullback (comparison : RealizationPullbackComparison.{u})
    {A M B : SSet.{u}} (f : A ⟶ B) (q : M ⟶ B)
    {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (a : C(D, realization.obj A)) (b : C(D, realization.obj M))
    (h : ∀ d, realization.map f (a d) = realization.map q (b d)) :
    ∃ l : C(D, realization.obj (pullback f q)),
      (∀ d, realization.map (pullback.fst f q) (l d) = a d) ∧
        (∀ d, realization.map (pullback.snd f q) (l d) = b d) := by
  obtain ⟨e, he⟩ := comparison f q
  let D' := TopCat.of (ULift.{u} D)
  let : CompactlyGeneratedSpace D' :=
    inferInstanceAs (CompactlyGeneratedSpace (ULift.{u} D))
  have hc : Continuous
      (Y := compactlyGeneratedProduct (realization.obj A) (realization.obj M))
      (fun d : D => (a d, b d)) := by
    exact ((KTheoryFoundations.Topology.compactlyGeneratedProductContinuity D' _ _
      (fun d : D' => (a d.down, b d.down))).mpr
      ⟨a.continuous.comp continuous_uliftDown, b.continuous.comp continuous_uliftDown⟩).comp
      continuous_uliftUp
  let c : C(D, {p : compactlyGeneratedProduct (realization.obj A) (realization.obj M) //
      realization.map f p.1 = realization.map q p.2}) :=
    ⟨fun d => ⟨(a d, b d), h d⟩, hc.subtype_mk _⟩
  let l : C(D, realization.obj (pullback f q)) := ⟨fun z => e.symm (c z), e.symm.continuous.comp c.continuous⟩
  have hp (x : D) : (realization.map (pullback.fst f q) (l x),
      realization.map (pullback.snd f q) (l x)) = (a x, b x) := by
    rw [← he]
    exact congrArg Subtype.val (e.apply_symm_apply (c x))
  exact ⟨l, fun x => congrArg Prod.fst (hp x), fun x => congrArg Prod.snd (hp x)⟩

private def RelativeCubePathLifting {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (d : ℕ) (a : C((I^Fin d) × I, B)) (b : C(I^Fin d, E)),
    (∀ x, p (b x) = a (x, 1)) →
    (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, a (x, s) = a (x, 1)) →
    ∃ l : C((I^Fin d) × I, E),
      (∀ x s, p (l (x, s)) = a (x, s)) ∧ (∀ x, l (x, 1) = b x) ∧
      (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, l (x, s) = b x)

/-- The general cube problem reduces to the case of finite simplicial bases. -/
private theorem relativeLifting_of_finiteBases
    (finiteLift : ∀ {M B : SSet.{u}} (q : M ⟶ B) [Fibration q] [SSet.Finite B],
      FiberwiseMinimal q → RelativeCubePathLifting (realization.map q).hom) :
    minimalRealizationRelativeCubePathLifting.{u} := by
  intro comparison support M B q hq hm d a b h₁ hb
  obtain ⟨A, hA, hsub⟩ := support B (Set.range a) (isCompact_range a.continuous)
  let f := A.ι
  let j := realization.map f
  have he := (KTheoryFoundations.Topology.realizationSubcomplexClosedEmbedding A).isEmbedding
  let a' : C((I^Fin d) × I, realization.obj (A : SSet.{u})) :=
    ⟨fun z => he.toHomeomorph.symm ⟨a z, hsub (Set.mem_range_self z)⟩,
      he.toHomeomorph.symm.continuous.comp (a.continuous.subtype_mk _)⟩
  have ha' (z : (I^Fin d) × I) : j (a' z) = a z := by
    exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply
      ⟨a z, hsub (Set.mem_range_self z)⟩)
  let a₁ : C(I^Fin d, realization.obj (A : SSet.{u})) :=
    a'.comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
  obtain ⟨b', hfst, hsnd⟩ := liftToRealizedPullback comparison f q a₁ b
    (fun x => (ha' (x, 1)).trans (h₁ x).symm)
  have : SSet.Finite (A : SSet.{u}) := hA
  let r := pullback.fst f q
  have : Fibration r := pullback_fst_fibration f q
  obtain ⟨l, hl, hl₁, hlb⟩ := finiteLift r (minimal_pullback f q hm) d a' b' hfst
    (fun x hx s => he.injective (show j (a' (x, s)) = j (a' (x, 1)) by
      rw [ha', ha', hb x hx s]))
  refine ⟨(realization.map (pullback.snd f q)).hom.comp l, ?_,
    fun x => (congrArg (realization.map (pullback.snd f q)) (hl₁ x)).trans (hsnd x),
    fun x hx s => (congrArg (realization.map (pullback.snd f q)) (hlb x hx s)).trans (hsnd x)⟩
  intro x s
  change realization.map q (realization.map (pullback.snd f q) (l (x, s))) = a (x, s)
  rw [← TopCat.comp_app, ← realization.map_comp, ← pullback.condition,
    realization.map_comp, TopCat.comp_app]
  exact (congrArg j (hl x s)).trans (ha' (x, s))

open private productInverse productInverseCurried productInverse_projection
  productProjection realizationT2
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- The compactly generated product of realizations has the ordinary
product topology if the second realization is locally compact. -/
private def ordinaryRealizationProduct (X Y : SSet.{u})
    [LocallyCompactSpace (realization.obj Y)] :
    realization.obj X × realization.obj Y ≃ₜ
      compactlyGeneratedProduct (realization.obj X) (realization.obj Y) where
  toEquiv := Equiv.refl _
  continuous_toFun := by
    obtain ⟨e, he⟩ := KTheoryFoundations.Topology.realizationProduct X Y
    have h : Continuous (productInverse (X := X) (Y := Y)) :=
      ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Y)
    have he' (t : realization.obj X × realization.obj Y) : e.hom (productInverse t) = t := by
      obtain ⟨z, rfl⟩ := (TopCat.homeoOfIso e).surjective t
      have hp : e.hom z = productProjection X Y z := he z
      change e.hom (productInverse (e.hom z)) = e.hom z
      calc
        e.hom (productInverse (e.hom z)) = e.hom (productInverse (productProjection X Y z)) :=
          congrArg (fun w => e.hom (productInverse w)) hp
        _ = e.hom z := congrArg e.hom (productInverse_projection X Y z)
    exact (e.hom.hom.continuous.comp h).congr he'
  continuous_invFun := by
    exact @continuous_from_compactlyGenerated.{u, u, u} _ _
      (inferInstance : TopologicalSpace (_ × _)) (inferInstance : TopologicalSpace (_ × _))
      id (fun _ g => g.continuous)

private theorem continuous_into_simplex_product (n : ℕ) (M : SSet.{u}) :
    Continuous (X := realization.obj (Δ[n] : SSet.{u}) × realization.obj M)
      (Y := compactlyGeneratedProduct (realization.obj (Δ[n] : SSet.{u})) (realization.obj M))
      id := by
  let D : SSet.{u} := Δ[n]
  let eh := SimplexCategory.toTopHomeo.{u} ⦋n⦌
  have : CompactSpace (realization.obj D) := eh.symm.compactSpace
  let : T2Space (realization.obj D) := realizationT2 D
  have : LocallyCompactSpace (realization.obj D) := by infer_instance
  obtain ⟨e, he⟩ := KTheoryFoundations.Topology.realizationProduct D M
  obtain ⟨e', he'⟩ := KTheoryFoundations.Topology.realizationProduct M D
  have hc := e.hom.hom.continuous.comp
    ((realization.map (β_ M D).hom).hom.continuous.comp
      (e'.inv.hom.continuous.comp
        ((ordinaryRealizationProduct M D).continuous.comp continuous_swap)))
  apply hc.congr
  intro x
  let y := e'.inv (x.2, x.1)
  have hy := (he' y).symm.trans (e'.inv_hom_id_apply (x.2, x.1))
  change e.hom (realization.map (β_ M D).hom y) = x
  rw [he]
  apply Prod.ext
  · change realization.map (fst D M) (realization.map (β_ M D).hom y) = x.1
    rw [← TopCat.comp_app, ← realization.map_comp, braiding_hom_fst]
    exact congrArg Prod.snd hy
  · change realization.map (snd D M) (realization.map (β_ M D).hom y) = x.2
    rw [← TopCat.comp_app, ← realization.map_comp, braiding_hom_snd]
    exact congrArg Prod.fst hy

private def simplexProductHomeomorph (n : ℕ) (M : SSet.{u}) :
    realization.obj (Δ[n] : SSet.{u}) × realization.obj M ≃ₜ
      compactlyGeneratedProduct (realization.obj (Δ[n] : SSet.{u})) (realization.obj M) where
  toEquiv := Equiv.refl _
  continuous_toFun := continuous_into_simplex_product n M
  continuous_invFun := by
    exact @continuous_from_compactlyGenerated.{u, u, u} _ _
      (inferInstance : TopologicalSpace (_ × _)) (inferInstance : TopologicalSpace (_ × _))
      id (fun _ g => g.continuous)

/-- The canonical realized pullback over a standard simplex is an ordinary
product over that simplex, with the realization of the simplicial vertex
fiber as a possible model fiber. -/
private theorem realizedSimplexTrivialization (comparison : RealizationPullbackComparison.{u})
    {M B : SSet.{u}} (q : M ⟶ B) [Fibration q] (hm : FiberwiseMinimal q)
    (n : ℕ) (a : Δ[n] ⟶ B) :
    ∃ (F : SSet.{u}) (e : (realization.obj (Δ[n] : SSet.{u}) × realization.obj F) ≃ₜ
        {p : realization.obj (Δ[n] : SSet.{u}) × realization.obj M //
          realization.map a p.1 = realization.map q p.2}),
      ∀ z, (e z).val.1 = z.1 := by
  let D : SSet.{u} := Δ[n]
  obtain ⟨F, t, ht⟩ := minimalTrivializationOverSimplex q hm n a
  obtain ⟨i, hi⟩ := KTheoryFoundations.Topology.realizationProduct D F
  obtain ⟨j, hj⟩ := comparison a q
  let k := simplexProductHomeomorph n M
  let i' : realization.obj D × realization.obj F ≃ₜ realization.obj (D ⊗ F) :=
    (simplexProductHomeomorph n F).trans (TopCat.homeoOfIso i).symm
  let j' := (TopCat.homeoOfIso (realization.mapIso t)).trans j
  let e : (realization.obj D × realization.obj F) ≃ₜ
      {p : realization.obj D × realization.obj M //
        realization.map a p.1 = realization.map q p.2} :=
    (i'.trans j').trans (k.symm.subtype (fun _ => Iff.rfl))
  refine ⟨F, e, fun z => ?_⟩
  change (j (realization.map t.hom (i' z))).val.1 = z.1
  rw [hj]
  change realization.map (pullback.fst a q) (realization.map t.hom (i' z)) = z.1
  rw [← TopCat.comp_app, ← realization.map_comp, ht]
  have h := (hi (i' z)).symm.trans (i.inv_hom_id_apply ((simplexProductHomeomorph n F) z))
  exact congrArg Prod.fst h

section TopologicalTransport

open Set Function
universe v w z

/-- Transport inside one open chart, leaving the point unchanged when its
base value is unchanged. -/
private structure LocalTransport {E : Type v} {B : Type w}
    [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) (U : Set B) where
  move : C({v : E × B // p v.1 ∈ U ∧ v.2 ∈ U}, E)
  over : ∀ v, p (move v) = v.val.2
  fixed : ∀ v, p v.val.1 = v.val.2 → move v = v.val.1

/-- Extend a move by the identity off a closed set, provided the move is
defined in a neighborhood of that set. -/
private theorem extendLocalTransport {D : Type z} {E : Type v} {B : Type w}
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) {U : Set B} (hU : IsOpen U) (T : LocalTransport p U)
    (b : C(D, E)) (c : C(D, B)) {K : Set D} (hK : IsClosed K)
    (hKU : ∀ x ∈ K, p (b x) ∈ U ∧ c x ∈ U)
    (heq : ∀ x ∉ K, p (b x) = c x) :
    ∃ l : C(D, E), (∀ x, p (l x) = c x) ∧
      (∀ x, p (b x) = c x → l x = b x) := by
  classical
  let V : Set D := {x | p (b x) ∈ U ∧ c x ∈ U}
  have hV : IsOpen V := (hU.preimage (p.continuous.comp b.continuous)).inter
    (hU.preimage c.continuous)
  let liftOnV : C(V, E) := T.move.comp
    ⟨fun x => ⟨(b x.val, c x.val), x.property⟩,
      ((b.continuous.comp continuous_subtype_val).prodMk
        (c.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let l (x : D) : E := if hx : x ∈ V then liftOnV ⟨x, hx⟩ else b x
  have hl (x : D) (hx : p (b x) = c x) : l x = b x := by
    by_cases hv : x ∈ V
    · dsimp only [l]
      rw [dite_eq_left hv]
      exact T.fixed ⟨(b x, c x), hv⟩ hx
    · simp [l, hv]
  have hc : Continuous l := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ V
    · apply (continuousWithinAt_iff_continuousAt (hV.mem_nhds hx)).mp
      have hcont : ContinuousOn l V := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        exact liftOnV.continuous.congr (fun y => by simp [l, y.property])
      exact hcont x hx
    · apply b.continuous.continuousAt.congr
      filter_upwards [hK.isOpen_compl.mem_nhds (fun hk => hx (hKU x hk))] with y hy
      exact (hl y (heq y hy)).symm
  refine ⟨⟨l, hc⟩, fun x => ?_, hl⟩
  by_cases hv : x ∈ V
  · change p (l x) = c x
    dsimp only [l]
    rw [dite_eq_left hv]
    exact T.over ⟨(b x, c x), hv⟩
  · have hx := heq x (fun hk => hv (hKU x hk))
    change p (l x) = c x
    rw [hl x hx, hx]

/-- A family whose individual tracks lie in transport charts can be lifted
from time zero. The lift at time one is continuous in the parameter and
preserves the given lift on each constant track. -/
private theorem liftShortFamily {D : Type z} {E : Type v} {B : Type w}
    [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (H : C(D × I, B)) (b : C(D, E))
    (hb : ∀ x, p (b x) = H (x, 0))
    (loc : ∀ x : D, ∃ U : Set B, IsOpen U ∧ Nonempty (LocalTransport p U) ∧
      ∀ t : I, H (x, t) ∈ U) :
    ∃ l : C(D, E), (∀ x, p (l x) = H (x, 1)) ∧
      (∀ x, (∀ t : I, H (x, t) = H (x, 0)) → l x = b x) := by
  classical
  choose U hU T htrack using loc
  have htube (x : D) : ({x} : Set D) ×ˢ (univ : Set I) ⊆ H ⁻¹' U x := by
    rintro ⟨y, t⟩ ⟨hy, _⟩
    change y = x at hy
    subst y
    exact htrack x t
  have hneigh (x : D) : ∃ V : Set D, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ t : I, H (y, t) ∈ U x := by
    obtain ⟨V, W, hV, _, hx, hW, hprod⟩ := generalized_tube_lemma
      isCompact_singleton isCompact_univ ((hU x).preimage H.continuous) (htube x)
    exact ⟨V, hV, hx rfl, fun y hy t => hprod ⟨hy, hW (mem_univ t)⟩⟩
  choose V hV hVx hVU using hneigh
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hVx x⟩)
  have hcov : (univ : Set D) ⊆ ⋃ i : J, V i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hij, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hij⟩, hix⟩
  obtain ⟨φ, hφ⟩ := BumpCovering.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : J => V i.val) (fun i => hV i.val) (locallyFinite_of_finite _) hcov
  let w (i : J) : C(D, I) :=
    ⟨fun x => ⟨φ i x, φ.nonneg i x, φ.le_one i x⟩, (φ i).continuous.subtype_mk _⟩
  let time (s : Finset J) : C(D, I) :=
    ⟨fun x => s.sup (fun i => w i x), Continuous.finset_sup_apply (fun i _ => (w i).continuous)⟩
  have steps (s : Finset J) : ∃ l : C(D, E), (∀ x, p (l x) = H (x, time s x)) ∧
      (∀ x, (∀ t : I, H (x, t) = H (x, 0)) → l x = b x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b, hb, fun _ _ => rfl⟩
    | @insert i s _ ih =>
      obtain ⟨l, hl, hlc⟩ := ih
      let c : C(D, B) := H.comp ((ContinuousMap.id D).prodMk (time (insert i s)))
      have hc (x : D) (hx : x ∉ tsupport (φ i)) : p (l x) = c x := by
        have hw : w i x = 0 := by
          apply Subtype.ext
          exact notMem_support.mp (fun h => hx (subset_tsupport _ h))
        rw [hl]
        change H (x, s.sup (fun j => w j x)) = H (x, (insert i s).sup (fun j => w j x))
        rw [Finset.sup_insert, hw]
        exact congrArg (fun t : I => H (x, t)) (bot_sup_eq _).symm
      obtain ⟨l', h', hf'⟩ := extendLocalTransport p (hU i.val) (T i.val).some l c
        isClosed_closure (fun x hx => by
          have hVx' := hφ i hx
          rw [hl]
          exact ⟨hVU _ _ hVx' _, hVU _ _ hVx' _⟩) hc
      exact ⟨l', h', fun x hs => (hf' x ((hl x).trans ((hs _).trans (hs _).symm))).trans
        (hlc x hs)⟩
  obtain ⟨l, hl, he⟩ := steps Finset.univ
  have ht (x : D) : time Finset.univ x = 1 := by
    let i := φ.ind x (mem_univ x)
    have hi : w i x = 1 := Subtype.ext (φ.ind_apply _ _)
    apply top_unique
    change (1 : I) ≤ Finset.univ.sup (fun j => w j x)
    rw [← hi]
    exact Finset.le_sup (f := fun j => w j x) (Finset.mem_univ i)
  exact ⟨l, fun x => by rw [hl, ht], he⟩

/-- Local transport on an open cover gives backward lifting for cube
families, with every stationary track lifted constantly. -/
private theorem liftFromLocalTransport {X : Type z} {E : Type v} {B : Type w}
    [MetricSpace X] [CompactSpace X] [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B))
    (loc : ∀ y : B, ∃ U : Set B, y ∈ U ∧ IsOpen U ∧ Nonempty (LocalTransport p U))
    (a : C(X × I, B)) (b : C(X, E)) (hb : ∀ x, p (b x) = a (x, 1)) :
    ∃ l : C(X × I, E), (∀ x s, p (l (x, s)) = a (x, s)) ∧ (∀ x, l (x, 1) = b x) ∧
      (∀ x, (∀ s : I, a (x, s) = a (x, 1)) → ∀ s : I, l (x, s) = b x) := by
  classical
  choose U hy hU T using loc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun y => a ⁻¹' U y) isCompact_univ (fun y => (hU y).preimage a.continuous)
    (fun x _ => mem_iUnion.mpr ⟨a x, hy (a x)⟩)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by positivity
  let timeFraction (k : ℕ) : I :=
    ⟨min 1 ((k : ℝ) / R), le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hR.le),
      min_le_left ..⟩
  have time_le (k : ℕ) (hk : k ≤ N + 1) : (timeFraction k : ℝ) = (k : ℝ) / R := by
    apply min_eq_right
    rw [div_le_one hR]
    dsimp only [R]
    exact_mod_cast hk
  let time (k : ℕ) : C(X × I, I) :=
    ⟨fun z => Icc.convexComb 1 z.2 (timeFraction k),
      Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk (continuous_snd.prodMk continuous_const))⟩
  have t0 (z : X × I) : time 0 z = 1 := by
    change Icc.convexComb 1 z.2 (timeFraction 0) = 1
    have h : timeFraction 0 = 0 := Subtype.ext (by rw [time_le 0 (by omega)]; simp)
    rw [h, Icc.convexComb_zero]
  have tN (z : X × I) : time (N + 1) z = z.2 := by
    change Icc.convexComb 1 z.2 (timeFraction (N + 1)) = z.2
    have h : timeFraction (N + 1) = 1 := Subtype.ext (by
      rw [time_le (N + 1) le_rfl]
      simp [R, hR.ne'])
    rw [h, Icc.convexComb_one]
  let fixed (z : X × I) : Prop := (∀ s : I, a (z.1, s) = a (z.1, 1)) ∨ z.2 = 1
  have go (k : ℕ) (hk : k ≤ N + 1) :
      ∃ l : C(X × I, E), (∀ z : X × I, p (l z) = a (z.1, time k z)) ∧
        (∀ z, fixed z → l z = b z.1) := by
    induction k with
    | zero => exact ⟨b.comp .fst, fun z => by rw [t0]; exact hb z.1, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨l, hl, hlf⟩ := ih (by omega)
      let τ (z : (X × I) × I) : I :=
        Icc.convexComb (time k z.1) (time (k + 1) z.1) z.2
      let H : C((X × I) × I, B) :=
        a.comp ⟨fun z => (z.1.1, τ z),
          (continuous_fst.comp continuous_fst).prodMk
            (Icc.continuous_convexComb_prod.comp
              (((time k).continuous.comp continuous_fst).prodMk
                (((time (k + 1)).continuous.comp continuous_fst).prodMk continuous_snd)))⟩
      have hH₀ (z : X × I) : H (z, 0) = a (z.1, time k z) := by
        change a (z.1, Icc.convexComb (time k z) (time (k + 1) z) 0) = _
        rw [Icc.convexComb_zero]
      have hH₁ (z : X × I) : H (z, 1) = a (z.1, time (k + 1) z) := by
        change a (z.1, Icc.convexComb (time k z) (time (k + 1) z) 1) = _
        rw [Icc.convexComb_one]
      obtain ⟨l', hl', hfix⟩ := liftShortFamily p H l (fun z => (hl z).trans (hH₀ z).symm)
        (fun z => by
          obtain ⟨y, hy'⟩ := hleb (z.1, time k z) (mem_univ _)
          refine ⟨U y, hU y, T y, fun s => hy' ?_⟩
          change (z.1, τ (z, s)) ∈ Metric.ball (z.1, time k z) δ
          rw [Metric.mem_ball, dist_prod_same_left]
          change |(τ (z, s) : ℝ) - (time k z : ℝ)| < δ
          have hsub : (time (k + 1) z : ℝ) - (time k z : ℝ) = ((z.2 : ℝ) - 1) / R := by
            change (Icc.convexComb 1 z.2 (timeFraction (k + 1)) : ℝ) -
              (Icc.convexComb 1 z.2 (timeFraction k) : ℝ) = _
            simp only [Icc.coe_convexComb, (show ((1 : I) : ℝ) = 1 from rfl), time_le _ hk,
              time_le k (by omega), Nat.cast_succ]
            ring
          have hsub' : (τ (z, s) : ℝ) - (time k z : ℝ) =
              (s : ℝ) * (((z.2 : ℝ) - 1) / R) := by
            change (Icc.convexComb (time k z) (time (k + 1) z) s : ℝ) - (time k z : ℝ) = _
            rw [Icc.coe_convexComb, ← hsub]
            ring
          rw [hsub', abs_mul, abs_div, abs_of_nonneg s.2.1, abs_of_pos hR,
            abs_of_nonpos (sub_nonpos.mpr z.2.2.2)]
          apply lt_of_le_of_lt _ hN
          calc
            _ ≤ -(↑z.2 - 1) / R := mul_le_of_le_one_left
              (div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr z.2.2.2)) hR.le) s.2.2
            _ ≤ 1 / R := div_le_div_of_nonneg_right (by linarith [z.2.2.1]) hR.le)
      refine ⟨l', fun z => (hl' z).trans (hH₁ z), fun z hz => ?_⟩
      apply (hfix z ?_).trans (hlf z hz)
      intro s
      rcases hz with hz | hz
      · exact (hz (τ (z, s))).trans (hz (τ (z, 0))).symm
      · have h (i : ℕ) : time i z = 1 := by
          change Icc.convexComb 1 z.2 (timeFraction i) = 1
          rw [hz, Icc.convexComb_eq]
        change a (z.1, τ (z, s)) = a (z.1, τ (z, 0))
        dsimp only [τ]
        rw [h k, h (k + 1), Icc.convexComb_eq, Icc.convexComb_eq]
  obtain ⟨l, hl, hlf⟩ := go (N + 1) le_rfl
  exact ⟨l, fun x s => by rw [hl, tN], fun x => hlf (x, 1) (Or.inr rfl),
    fun x hx s => hlf (x, s) (Or.inl hx)⟩

end TopologicalTransport

section Attachment

open Set Function
universe v w d e

private abbrev TopPullback {D : Type d} {P : Type e} {B : Type w}
    [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace B]
    (a : C(D, B)) (g : C(P, B)) :=
  {z : D × P // a z.1 = g z.2}

private theorem continuousOn_of_pullback {D : Type d} {P : Type e} {B : Type w} {Z : Type v}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace P] [TopologicalSpace B] [T2Space B]
    [TopologicalSpace Z] (a : C(D, B)) (g : C(P, B)) (f : P → Z)
    (hc : Continuous (fun z : TopPullback a g => f z.val.2)) :
    ContinuousOn f (g ⁻¹' range a) := by
  let P' := g ⁻¹' range a
  let s : TopPullback a g → P' :=
    fun z => ⟨z.val.2, ⟨z.val.1, z.property⟩⟩
  have hS : IsClosed (Set.ofPred (fun z : D × P => a z.1 = g z.2)) :=
    isClosed_eq (a.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)
  have hs : IsClosedMap s := by
    intro t ht
    have hh := (isClosedMap_snd_of_compactSpace.comp
      hS.isClosedEmbedding_subtypeVal.isClosedMap) t ht
    have he : s '' t = (Subtype.val : P' → P) ⁻¹' ((Prod.snd ∘ Subtype.val) '' t) := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, he⟩
        exact ⟨v, hv, Subtype.ext he⟩
    rw [he]
    exact hh.preimage continuous_subtype_val
  have hsurj : Surjective s := by
    rintro ⟨x, ⟨d, hd⟩⟩
    exact ⟨⟨(d, x), hd⟩, rfl⟩
  have hq := hs.isQuotientMap
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _) hsurj
  exact continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr hc)

/-- A continuous map on the old-piece preimage and on the disk pullback
descends when the prescriptions agree on overlaps and disk fibers. -/
private theorem glueOverAttachment {D : Type d} {P : Type e} {B : Type w} {Z : Type v}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace P] [TopologicalSpace B] [T2Space B]
    [TopologicalSpace Z] (a : C(D, B)) (g : C(P, B)) {K : Set B} (hK : IsClosed K)
    (hg : ∀ x, g x ∈ K ∪ range a)
    (old : C(g ⁻¹' K, Z)) (cell : C(TopPullback a g, Z))
    (hov : ∀ z : TopPullback a g, ∀ h : g z.val.2 ∈ K, cell z = old ⟨z.val.2, h⟩)
    (hfib : ∀ z z' : TopPullback a g, z.val.2 = z'.val.2 → cell z = cell z') :
    ∃ f : C(P, Z), (∀ x h, f x = old ⟨x, h⟩) ∧
      (∀ z : TopPullback a g, f z.val.2 = cell z) := by
  classical
  have hr (x : P) (hx : g x ∉ K) : ∃ d, a d = g x := (hg x).resolve_left hx
  let f (x : P) : Z :=
    if hx : g x ∈ K then old ⟨x, hx⟩
    else cell ⟨((hr x hx).choose, x), (hr x hx).choose_spec⟩
  have h₀ (x : P) (hx : g x ∈ K) : f x = old ⟨x, hx⟩ := by simp [f, hx]
  have h₁ (z : TopPullback a g) : f z.val.2 = cell z := by
    by_cases hz : g z.val.2 ∈ K
    · exact (h₀ _ hz).trans (hov z hz).symm
    · dsimp only [f]
      rw [dite_eq_right hz]
      exact hfib _ _ rfl
  have hc₀ : ContinuousOn f (g ⁻¹' K) :=
    continuousOn_iff_continuous_domRestrict.mpr (old.continuous.congr (fun x => (h₀ x x.2).symm))
  have hc₁ := continuousOn_of_pullback a g f (cell.continuous.congr (fun x => (h₁ x).symm))
  have hc := hc₀.union_of_isClosed hc₁ (hK.preimage g.continuous)
    ((isCompact_range a.continuous).isClosed.preimage g.continuous)
  exact ⟨⟨f, continuousOn_univ.mp (hc.mono fun x _ => hg x)⟩, h₀, h₁⟩

/-- Coordinates on a pullback, expressed by mutually inverse maps on each
fiber. The chart is over a map, so the cell's attaching map need not be
injective on its boundary. -/
private structure FiberCoordinates {D : Type d} {E : Type e} {B : Type w}
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (a : C(D, B)) (F : Type v) [TopologicalSpace F] where
  encode : C(TopPullback a p, F)
  decode : C(D × F, E)
  over : ∀ df, p (decode df) = a df.1
  encode_decode : ∀ d f, encode ⟨(d, decode (d, f)), (over (d, f)).symm⟩ = f
  decode_encode : ∀ z : TopPullback a p, decode (z.val.1, encode z) = z.val.2

private def FiberCoordinates.reparametrize
    {D : Type d} {D' : Type v} {E : Type e} {B : Type w} {F : Type*}
    [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : C(E, B)} {a : C(D, B)} (c : FiberCoordinates p a F)
    (r : C(D', D)) : FiberCoordinates p (a.comp r) F where
  encode := c.encode.comp
    ⟨fun z => ⟨(r z.val.1, z.val.2), z.property⟩,
      ((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  decode := c.decode.comp (r.prodMap (.id F))
  over _ := c.over _
  encode_decode _ _ := c.encode_decode _ _
  decode_encode z := c.decode_encode ⟨(r z.val.1, z.val.2), z.property⟩

private theorem realizedSimplexCoordinates (comparison : RealizationPullbackComparison.{u})
    {M B : SSet.{u}} (q : M ⟶ B) [Fibration q] (hm : FiberwiseMinimal q)
    (n : ℕ) (a : Δ[n] ⟶ B) :
    ∃ F : TopCat.{u}, Nonempty (FiberCoordinates (realization.map q).hom
      (realization.map a).hom F) := by
  obtain ⟨F, h, hh⟩ := realizedSimplexTrivialization comparison q hm n a
  refine ⟨realization.obj F, ⟨{
    encode := ⟨fun z => (h.symm z).2, continuous_snd.comp h.symm.continuous⟩
    decode := ⟨fun z => (h z).val.2, continuous_snd.comp (continuous_subtype_val.comp h.continuous)⟩
    over := fun z => (h z).property.symm.trans (congrArg (realization.map a) (hh z))
    encode_decode := ?_
    decode_encode := ?_ }⟩⟩
  · intro d f
    let z : TopPullback (realization.map a).hom (realization.map q).hom :=
      ⟨(d, (h (d, f)).val.2),
        (congrArg (realization.map a) (hh (d, f))).symm.trans (h (d, f)).property⟩
    change (h.symm z).2 = f
    have hs : h (d, f) = z := Subtype.ext (Prod.ext (hh _) rfl)
    rw [← hs, Homeomorph.symm_apply_apply]
  · intro z
    have hp : (h.symm z).1 = z.val.1 := (hh _).symm.trans
      (congrArg (fun v => v.val.1) (h.apply_symm_apply z))
    change (h (z.val.1, (h.symm z).2)).val.2 = z.val.2
    rw [← hp, Prod.eta, Homeomorph.apply_symm_apply]

private def inclusionMap {B : Type w} [TopologicalSpace B] (U : Set B) : C(U, B) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def restrictMap {D : Type d} {B : Type w} [TopologicalSpace D] [TopologicalSpace B]
    (a : C(D, B)) (V : Set D) : C(V, B) :=
  a.comp (inclusionMap V)

/-- Compatible fiber coordinates on the old and newly attached pieces
give fiber coordinates on their union. -/
private theorem glueCoordinates {D : Type d} {E : Type e} {B : Type w} {F : Type v}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace F]
    (p : C(E, B)) (a : C(D, B)) {K U U' : Set B} {V : Set D}
    (hK : IsClosed K) (hu : ∀ x ∈ U', x ∈ K ↔ x ∈ U)
    (hv : ∀ d, a d ∈ U' ↔ d ∈ V) (hcover : U' ⊆ K ∪ range a)
    (hinj : InjOn a (a ⁻¹' K)ᶜ)
    (old : FiberCoordinates p (inclusionMap U) F)
    (cell : FiberCoordinates p (restrictMap a V) F)
    (agree : ∀ (d : V) (h : a d.val ∈ U) (f : F),
      cell.decode (d, f) = old.decode (⟨a d.val, h⟩, f)) :
    Nonempty (FiberCoordinates p (inclusionMap U') F) := by
  let g : C(U' × F, B) := (inclusionMap U').comp .fst
  let oldD : C(g ⁻¹' K, E) := old.decode.comp
    ⟨fun z => (⟨z.val.1.val, (hu _ z.val.1.2).mp z.2⟩, z.val.2),
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
        |>.prodMk (continuous_snd.comp continuous_subtype_val)⟩
  let cellD : C(TopPullback a g, E) := cell.decode.comp
    ⟨fun z => (⟨z.val.1, (hv _).mp (z.property.symm ▸ z.val.2.1.2)⟩, z.val.2.2),
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩
  have decagree (z : TopPullback a g) (h : g z.val.2 ∈ K) : cellD z = oldD ⟨z.val.2, h⟩ := by
    change _ = old.decode (⟨g z.val.2, (hu _ z.val.2.1.2).mp h⟩, z.val.2.2)
    have hz : a z.val.1 ∈ U := z.property.symm ▸ (hu _ z.val.2.1.2).mp h
    exact (agree ⟨z.val.1, (hv _).mp (z.property.symm ▸ z.val.2.1.2)⟩ hz z.val.2.2).trans
      (congrArg (fun b : U => old.decode (b, z.val.2.2)) (Subtype.ext z.property))
  have decfib (z z' : TopPullback a g) (h : z.val.2 = z'.val.2) : cellD z = cellD z' := by
    by_cases hz : g z.val.2 ∈ K
    · rw [decagree z hz, decagree z' (h ▸ hz)]
      exact congrArg oldD (Subtype.ext h)
    · have hd : z.val.1 = z'.val.1 :=
        hinj (fun hh => hz (z.property ▸ hh))
          (fun hh => hz (h.symm ▸ (z'.property ▸ hh)))
          (z.property.trans ((congrArg g h).trans z'.property.symm))
      exact congrArg cellD (Subtype.ext (Prod.ext hd h))
  obtain ⟨decode, hdold, hdcell⟩ := glueOverAttachment a g hK
    (fun z => hcover z.1.property) oldD cellD decagree decfib
  let gE : C(TopPullback (inclusionMap U') p, B) :=
    ⟨fun z => z.val.1.val, continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)⟩
  let oldE : C(gE ⁻¹' K, F) := old.encode.comp
    ⟨fun z => ⟨(⟨z.val.val.1.val, (hu _ z.val.val.1.property).mp z.property⟩,
      z.val.val.2), z.val.property⟩,
      (((continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  let cellE : C(TopPullback a gE, F) := cell.encode.comp
    ⟨fun z => ⟨(⟨z.val.1, (hv _).mp (z.property.symm ▸ z.val.2.val.1.property)⟩,
      z.val.2.val.2), z.property.trans z.val.2.property⟩,
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩
  have encagree (z : TopPullback a gE) (h : gE z.val.2 ∈ K) : cellE z = oldE ⟨z.val.2, h⟩ := by
    let d : V := ⟨z.val.1, (hv _).mp (z.property.symm ▸ z.val.2.val.1.property)⟩
    let x : U := ⟨gE z.val.2, (hu _ z.val.2.val.1.property).mp h⟩
    let v : TopPullback (restrictMap a V) p :=
      ⟨(d, z.val.2.val.2), z.property.trans z.val.2.property⟩
    have hc : old.decode (x, cell.encode v) = z.val.2.val.2 := by
      have ha := agree d (z.property.symm ▸ x.2) (cell.encode v)
      exact (congrArg (fun b : U => old.decode (b, cell.encode v))
        (Subtype.ext z.property.symm)).trans (ha.symm.trans (cell.decode_encode v))
    have he := old.encode_decode x (cell.encode v)
    change cell.encode v = old.encode ⟨(x, z.val.2.val.2), z.val.2.property⟩
    exact he.symm.trans (congrArg old.encode (Subtype.ext (Prod.ext rfl hc)))
  have encfib (z z' : TopPullback a gE) (h : z.val.2 = z'.val.2) : cellE z = cellE z' := by
    by_cases hz : gE z.val.2 ∈ K
    · rw [encagree z hz, encagree z' (h ▸ hz)]
      exact congrArg oldE (Subtype.ext h)
    · have hd : z.val.1 = z'.val.1 :=
        hinj (fun hh => hz (z.property ▸ hh))
          (fun hh => hz (h.symm ▸ (z'.property ▸ hh)))
          (z.property.trans ((congrArg gE h).trans z'.property.symm))
      exact congrArg cellE (Subtype.ext (Prod.ext hd h))
  obtain ⟨encode, heold, hecell⟩ := glueOverAttachment a gE hK
    (fun z => hcover z.val.1.property) oldE cellE encagree encfib
  have ho (xf : U' × F) : p (decode xf) = xf.1.val := by
    rcases hcover xf.1.2 with hk | ⟨d, hd⟩
    · rw [hdold xf hk]
      exact old.over _
    · rw [hdcell ⟨(d, xf), hd⟩]
      exact (cell.over _).trans hd
  refine ⟨⟨encode, decode, ho, ?_, ?_⟩⟩
  · intro x f
    rcases hcover x.2 with hk | ⟨d, hd⟩
    · rw [heold _ hk]
      change old.encode ⟨(⟨x.val, (hu _ x.2).mp hk⟩, decode (x, f)), _⟩ = f
      have h := old.encode_decode ⟨x.val, (hu _ x.2).mp hk⟩ f
      refine (congrArg old.encode (Subtype.ext ?_)).trans h
      exact Prod.ext rfl (hdold (x, f) hk)
    · rw [hecell ⟨(d, ⟨(x, decode (x, f)), (ho (x, f)).symm⟩), hd⟩]
      have h := cell.encode_decode ⟨d, (hv _).mp (hd.symm ▸ x.2)⟩ f
      refine (congrArg cell.encode (Subtype.ext ?_)).trans h
      exact Prod.ext rfl (hdcell ⟨(d, (x, f)), hd⟩)
  · intro z
    rcases hcover z.val.1.2 with hk | ⟨d, hd⟩
    · rw [hdold _ hk]
      change old.decode (⟨z.val.1.val, (hu _ z.val.1.2).mp hk⟩, encode z) = z.val.2
      rw [heold z hk]
      exact old.decode_encode ⟨(⟨z.val.1.val, (hu _ z.val.1.2).mp hk⟩, z.val.2),
        z.property⟩
    · rw [hdcell ⟨(d, (z.val.1, encode z)), hd⟩]
      change cell.decode (⟨d, (hv _).mp (hd.symm ▸ z.val.1.2)⟩, encode z) = z.val.2
      rw [hecell ⟨(d, z), hd⟩]
      exact cell.decode_encode ⟨(⟨d, (hv _).mp (hd.symm ▸ z.val.1.2)⟩, z.val.2),
        hd.trans z.property⟩

/-- Change the fiber coordinates over a collar by the transition at its
retraction onto the old piece. -/
private theorem coordinatesAlongCollar
    {D : Type d} {E : Type e} {B : Type w} {F G : Type v}
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace G]
    (p : C(E, B)) (a : C(D, B)) {U : Set B} {V : Set D}
    (old : FiberCoordinates p (inclusionMap U) F) (cell : FiberCoordinates p a G)
    (r : C(V, D)) (hr : ∀ x, a (r x) ∈ U) :
    ∃ c : FiberCoordinates p (restrictMap a V) F,
      ∀ (x : V) (h : a x.val ∈ U) (f : F), r x = x.val →
        c.decode (x, f) = old.decode (⟨a x.val, h⟩, f) := by
  let j : C(V, U) := ⟨fun x => ⟨a (r x), hr x⟩,
    (a.continuous.comp r.continuous).subtype_mk _⟩
  let c := cell.reparametrize (inclusionMap V)
  let rG : C(V × G, E) := cell.decode.comp (r.prodMap (.id G))
  let jF : C(V × F, E) := old.decode.comp (j.prodMap (.id F))
  let forward : C(V × G, F) := old.encode.comp
    ⟨fun x => ⟨(j x.1, rG x), (cell.over (r x.1, x.2)).symm⟩,
      ((j.continuous.comp continuous_fst).prodMk rG.continuous).subtype_mk _⟩
  let back : C(V × F, G) := cell.encode.comp
    ⟨fun x => ⟨(r x.1, jF x), (old.over (j x.1, x.2)).symm⟩,
      ((r.continuous.comp continuous_fst).prodMk jF.continuous).subtype_mk _⟩
  have hfg (x : V) (g : G) : back (x, forward (x, g)) = g := by
    change cell.encode ⟨(r x, old.decode (j x, old.encode
      ⟨(j x, cell.decode (r x, g)), _⟩)), _⟩ = g
    refine (congrArg cell.encode (Subtype.ext ?_)).trans (cell.encode_decode (r x) g)
    exact Prod.ext rfl (old.decode_encode ⟨(j x, cell.decode (r x, g)), _⟩)
  have hgf (x : V) (f : F) : forward (x, back (x, f)) = f := by
    change old.encode ⟨(j x, cell.decode (r x, cell.encode
      ⟨(r x, old.decode (j x, f)), _⟩)), _⟩ = f
    refine (congrArg old.encode (Subtype.ext ?_)).trans (old.encode_decode (j x) f)
    exact Prod.ext rfl (cell.decode_encode ⟨(r x, old.decode (j x, f)), _⟩)
  refine ⟨{
    encode := forward.comp
      ((⟨fun z : TopPullback (restrictMap a V) p => z.val.1,
        continuous_fst.comp continuous_subtype_val⟩ :
          C(TopPullback (restrictMap a V) p, V)).prodMk c.encode)
    decode := c.decode.comp ((ContinuousMap.fst : C(V × F, V)).prodMk back)
    over := fun x => c.over (x.1, back x)
    encode_decode := ?_
    decode_encode := ?_ }, ?_⟩
  · intro x f
    change forward (x, c.encode ⟨(x, c.decode (x, back (x, f))), _⟩) = f
    rw [c.encode_decode, hgf]
  · intro z
    change c.decode (z.val.1, back (z.val.1, forward (z.val.1, c.encode z))) = z.val.2
    rw [hfg, c.decode_encode]
  · intro x hx f hx'
    change cell.decode (x.val, cell.encode ⟨(r x, jF (x, f)), _⟩) = _
    have h := cell.decode_encode ⟨(r x, jF (x, f)), (old.over (j x, f)).symm⟩
    refine (congrArg (fun d : D => cell.decode (d, back (x, f))) hx'.symm).trans (h.trans ?_)
    exact congrArg (fun b : U => old.decode (b, f))
      (Subtype.ext (congrArg a hx'))

private def LocallyCoordinatizedOn {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (K : Set B) : Prop :=
  ∀ x ∈ K, ∃ U : Set B, x ∈ U ∧ U ⊆ K ∧ IsOpen ((Subtype.val : K → B) ⁻¹' U) ∧
    ∃ F : TopCat.{u}, Nonempty (FiberCoordinates p (inclusionMap U) F)

/-- The quotient topology of a compact old piece and a compact attaching disk. -/
private theorem isOpen_on_attachment {D : Type d} {B : Type w}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace B] [T2Space B]
    {K : Set B} (hK : IsCompact K) (a : C(D, B)) {U : Set B}
    (h₀ : IsOpen ((Subtype.val : K → B) ⁻¹' U)) (h₁ : IsOpen (a ⁻¹' U)) :
    IsOpen ((Subtype.val : (K ∪ range a : Set B) → B) ⁻¹' U) := by
  let h : C(K ⊕ D, (K ∪ range a : Set B)) :=
    ⟨fun x => Sum.elim (fun k : K => ⟨k.val, Or.inl k.property⟩)
      (fun d => ⟨a d, Or.inr (mem_range_self d)⟩) x, by
        apply continuous_sum_dom.mpr
        exact ⟨continuous_subtype_val.subtype_mk _, a.continuous.subtype_mk _⟩⟩
  have hs : Surjective h := by
    rintro ⟨b, hb | ⟨d, hd⟩⟩
    · exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩
    · exact ⟨Sum.inr d, Subtype.ext hd⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hq := h.continuous.isClosedMap.isQuotientMap h.continuous hs
  exact hq.isOpen_preimage.mp (isOpen_sum_iff.mpr ⟨h₀, h₁⟩)

private def emptyCoordinates {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (p : C(E, B)) : FiberCoordinates p (inclusionMap (∅ : Set B)) F where
  encode := ⟨fun z => z.val.1.property.elim, continuous_of_discreteTopology⟩
  decode := ⟨fun z => z.1.property.elim, continuous_of_discreteTopology⟩
  over z := z.1.property.elim
  encode_decode x _ := x.property.elim
  decode_encode z := z.val.1.property.elim

/-- Extend charts across a compact cell. The disk is injective off the
attaching boundary, and its collar retracts onto the boundary. -/
private theorem locallyCoordinatized_attach
    {D : Type d} {E B : Type u} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    (p : C(E, B)) (a : C(D, B)) {K : Set B} (hK : IsCompact K)
    (hOld : LocallyCoordinatizedOn p K)
    (hCell : ∃ F : TopCat.{u}, Nonempty (FiberCoordinates p a F))
    (hinj : InjOn a (a ⁻¹' K)ᶜ)
    {R : Set D} (hR : IsOpen R) (hsub : a ⁻¹' K ⊆ R)
    (r : C(R, D)) (hr : ∀ x : R, a (r x) ∈ K)
    (hfix : ∀ x : R, a x.val ∈ K → r x = x.val) :
    LocallyCoordinatizedOn p (K ∪ range a) := by
  intro x hx
  obtain ⟨G, ⟨cell⟩⟩ := hCell
  by_cases hk : x ∈ K
  · obtain ⟨U, hxU, hUK, hUo, F, ⟨old⟩⟩ := hOld x hk
    let rK : C(R, K) := ⟨fun z => ⟨a (r z), hr z⟩,
      (a.continuous.comp r.continuous).subtype_mk _⟩
    let V : Set D := (Subtype.val : R → D) '' (rK ⁻¹' ((Subtype.val : K → B) ⁻¹' U))
    have hV : IsOpen V := hR.isOpenMap_subtype_val _
      (hUo.preimage rK.continuous)
    have hVR : V ⊆ R := by rintro _ ⟨y, _, rfl⟩; exact y.property
    let r' : C(V, D) := r.comp ⟨fun z => ⟨z.val, hVR z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
    have hr' (z : V) : a (r' z) ∈ U := by
      obtain ⟨⟨y, hyR⟩, hy, he⟩ := z.property
      have eq : (⟨z.val, hVR z.property⟩ : R) = ⟨y, hyR⟩ := Subtype.ext he.symm
      change a (r ⟨z.val, hVR z.property⟩) ∈ U
      rwa [eq]
    have hvk (z : D) (hk : a z ∈ K) : z ∈ V ↔ a z ∈ U := by
      constructor
      · intro hz
        have hv := hr' ⟨z, hz⟩
        change a (r ⟨z, hVR hz⟩) ∈ U at hv
        rwa [hfix _ hk] at hv
      · intro hz
        have hzR := hsub hk
        refine ⟨⟨z, hzR⟩, ?_, rfl⟩
        change a (r ⟨z, hzR⟩) ∈ U
        rwa [hfix _ hk]
    let U' := U ∪ a '' V
    have hUK' : U' ⊆ K ∪ range a := by
      rintro b (hb | ⟨z, _, rfl⟩)
      · exact Or.inl (hUK hb)
      · exact Or.inr (mem_range_self z)
    have hu (b : B) (hb : b ∈ U') : b ∈ K ↔ b ∈ U := by
      constructor
      · intro hkb
        rcases hb with h | ⟨z, hz, rfl⟩
        · exact h
        · exact (hvk z hkb).mp hz
      · exact fun h => hUK h
    have hv (z : D) : a z ∈ U' ↔ z ∈ V := by
      refine ⟨?_, fun hz => Or.inr ⟨z, hz, rfl⟩⟩
      rintro (h | ⟨z', hz', he⟩)
      · exact (hvk z (hUK h)).mpr h
      · by_cases h : a z ∈ K
        · exact (hvk z h).mpr (he ▸ ((hvk z' (he.symm ▸ h)).mp hz'))
        · have hz : z' = z := hinj (fun hk' => h (he ▸ hk')) h he
          exact hz ▸ hz'
    have h₀ : (Subtype.val : K → B) ⁻¹' U' = Subtype.val ⁻¹' U := by
      ext b
      exact ⟨fun h => (hu b h).mp b.property, Or.inl⟩
    have h₁ : a ⁻¹' U' = V := Set.ext hv
    obtain ⟨c, hc⟩ := coordinatesAlongCollar p a old cell r' hr'
    exact ⟨U', Or.inl hxU, hUK',
      isOpen_on_attachment hK a (h₀.symm ▸ hUo) (h₁.symm ▸ hV), F,
      glueCoordinates p a hK.isClosed hu hv hUK' hinj old c
        (fun z hz f => hc z hz f (hfix _ (hUK hz)))⟩
  · let V := (a ⁻¹' K)ᶜ
    let U' := a '' V
    have hV : IsOpen V := (hK.isClosed.preimage a.continuous).isOpen_compl
    have hdisj (b : B) (hb : b ∈ U') : b ∉ K := by
      obtain ⟨z, hz, rfl⟩ := hb
      exact hz
    have hUK' : U' ⊆ K ∪ range a := by
      rintro _ ⟨z, _, rfl⟩
      exact Or.inr (mem_range_self z)
    have huv (z : D) : a z ∈ U' ↔ z ∈ V :=
      ⟨hdisj _, fun h => ⟨z, h, rfl⟩⟩
    have h₀ : (Subtype.val : K → B) ⁻¹' U' = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun b hb => hdisj b hb b.property)
    have h₁ : a ⁻¹' U' = V := Set.ext huv
    obtain ⟨z, rfl⟩ := hx.resolve_left hk
    refine ⟨U', ⟨z, hk, rfl⟩, hUK',
      isOpen_on_attachment hK a (h₀.symm ▸ isOpen_empty) (h₁.symm ▸ hV), G, ?_⟩
    exact glueCoordinates p a hK.isClosed
      (fun b hb => ⟨fun h => (hdisj b hb h).elim, fun h => h.elim⟩) huv hUK' hinj
      (emptyCoordinates p) (cell.reparametrize (inclusionMap V)) (fun _ h _ => h.elim)

private def FiberCoordinates.localTransport {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {p : C(E, B)} {U : Set B} (c : FiberCoordinates p (inclusionMap U) F) :
    LocalTransport p U where
  move := c.decode.comp
    ((⟨fun z : {v : E × B // p v.1 ∈ U ∧ v.2 ∈ U} => (⟨z.val.2, z.2.2⟩ : U),
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩ : C(_, U)).prodMk
      (c.encode.comp ⟨fun z => ⟨(⟨p z.val.1, z.2.1⟩, z.val.1), rfl⟩,
        (((p.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩))
  over z := c.over _
  fixed z he := by
    let x : U := ⟨p z.val.1, z.2.1⟩
    let y : U := ⟨z.val.2, z.2.2⟩
    change c.decode (y, c.encode ⟨(x, z.val.1), rfl⟩) = z.val.1
    rw [show y = x from Subtype.ext he.symm]
    exact c.decode_encode ⟨(x, z.val.1), rfl⟩

end Attachment

section RealizationCharts

open Set Function P202.Cellular

private abbrev puncturedDisk (n : ℕ) : Set (Disk n) :=
  {x | x.val ≠ 0}

private theorem puncturedDisk_isOpen (n : ℕ) : IsOpen (puncturedDisk n) :=
  (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl

private theorem radial_norm (n : ℕ) (x : puncturedDisk n) :
    ‖‖x.val.val‖⁻¹ • x.val.val‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)

private def radialRetraction (n : ℕ) : C(puncturedDisk n, Disk n) :=
  ⟨fun x => ⟨‖x.val.val‖⁻¹ • x.val.val, by
    rw [Metric.mem_closedBall, dist_zero_right, radial_norm]⟩, by
    let h : Continuous (fun x : puncturedDisk n => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_norm.comp h).inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul h)
      |>.subtype_mk _⟩

private theorem radialRetraction_fixed (n : ℕ) (x : puncturedDisk n)
    (hx : ‖x.val.val‖ = 1) : radialRetraction n x = x.val := by
  apply Subtype.ext
  change ‖x.val.val‖⁻¹ • x.val.val = x.val.val
  simp [hx]

private theorem disk_norm_le (n : ℕ) (x : Disk n) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

private theorem disjoint_cells_at_point {B : Type u} [TopologicalSpace B] [CWStructure B]
    {m n : ℕ} {d : Cell B m} {c : Cell B n} {y : B}
    (hd : y ∈ openCell B m d) (hc : y ∈ openCell B n c) :
    (⟨m, d⟩ : Σ k, Cell B k) = ⟨n, c⟩ := by
  by_contra h
  exact Set.disjoint_left.mp
    (CWStructure.disjoint_interiors (X := B) (mem_univ _) (mem_univ _) h) hd hc

private theorem characteristic_boundary {B : Type u} [TopologicalSpace B] [CWStructure B]
    {n : ℕ} (c : Cell B n) (x : Disk n) (h : ‖x.val‖ = 1) :
    characteristic B n c x ∈ skeletonLT B n := by
  let y : Sphere n := ⟨x.val, by simpa only [Metric.mem_sphere, dist_zero_right] using h⟩
  exact CWStructure.boundary_lands n c (mem_univ y)

private theorem characteristic_interior {B : Type u} [TopologicalSpace B] [CWStructure B]
    {n : ℕ} (c : Cell B n) (x : Disk n) (h : ‖x.val‖ < 1) :
    characteristic B n c x ∈ openCell B n c :=
  ⟨⟨x.val, by simpa only [Metric.mem_ball, dist_zero_right] using h⟩, rfl⟩

private theorem closedCell_old_or_open {B : Type u} [TopologicalSpace B] [CWStructure B]
    {n : ℕ} (c : Cell B n) :
    closedCell B n c ⊆ skeletonLT B n ∪ openCell B n c := by
  rintro _ ⟨x, rfl⟩
  rcases (disk_norm_le n x).lt_or_eq with h | h
  · exact Or.inr (characteristic_interior c x h)
  · exact Or.inl (characteristic_boundary c x h)

private theorem skeleton_succ_cells {B : Type u} [TopologicalSpace B] [CWStructure B]
    (n : ℕ) : skeletonLT B (n + 1) = skeletonLT B n ∪ ⋃ c : Cell B n, closedCell B n c := by
  ext y
  simp only [Set.mem_union, Set.mem_iUnion, skeletonLT]
  constructor
  · rintro ⟨m, hm, c, hc⟩
    rcases (Nat.lt_succ_iff.mp hm).lt_or_eq with hh | rfl
    · exact Or.inl ⟨m, hh, c, hc⟩
    · obtain ⟨x, hx⟩ := hc
      exact Or.inr ⟨c, interiorInclusion _ x, hx⟩
  · rintro (⟨m, hm, c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨m, by omega, c, hc⟩
    · rcases closedCell_old_or_open c hc with h | h
      · obtain ⟨m, hm, d, hd⟩ := by simpa only [skeletonLT, Set.mem_iUnion] using h
        exact ⟨m, by omega, d, hd⟩
      · exact ⟨n, by omega, c, h⟩

/-- Cellwise fiber coordinates extend inductively over any CW complex with
finitely many cells per dimension. Each finite skeleton is compact. -/
private theorem locallyCoordinatized_skeleton {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (p : C(E, B)) (finiteCells : ∀ n, Finite (Cell B n))
    (charts : ∀ n (c : Cell B n),
      ∃ F : TopCat.{u}, Nonempty (FiberCoordinates p (characteristic B n c) F)) (n : ℕ) :
    IsCompact (skeletonLT B n) ∧ LocallyCoordinatizedOn p (skeletonLT B n) := by
  classical
  induction n with
  | zero =>
    have h : skeletonLT B 0 = ∅ := by simp [skeletonLT]
    rw [h]
    exact ⟨isCompact_empty, fun _ h => h.elim⟩
  | succ n ih =>
    let K (s : Finset (Cell B n)) : Set B :=
      skeletonLT B n ∪ ⋃ c ∈ s, closedCell B n c
    have hs (s : Finset (Cell B n)) : IsCompact (K s) ∧ LocallyCoordinatizedOn p (K s) := by
      induction s using Finset.induction_on with
      | empty => simpa [K] using ih
      | @insert c s hc ihs =>
        let a := characteristic B n c
        have hK : K (insert c s) = K s ∪ range a := by
          simp only [K, Finset.set_biUnion_insert, closedCell, a]
          ac_rfl
        rw [hK]
        let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        have hdisj {y : B} (hy : y ∈ openCell B n c) : y ∉ K s := by
          rintro (h | h)
          · obtain ⟨m, hm, d, hd⟩ := by simpa only [skeletonLT, Set.mem_iUnion] using h
            have e := congrArg Sigma.fst (disjoint_cells_at_point hd hy)
            change m = n at e
            omega
          · obtain ⟨d, hd⟩ := mem_iUnion.mp h
            obtain ⟨hdS, hd⟩ := mem_iUnion.mp hd
            rcases closedCell_old_or_open d hd with h | h
            · obtain ⟨m, hm, d, hd⟩ := by simpa only [skeletonLT, Set.mem_iUnion] using h
              have e := congrArg Sigma.fst (disjoint_cells_at_point hd hy)
              change m = n at e
              omega
            · have e := disjoint_cells_at_point h hy
              have ed : d = c := eq_of_heq (Sigma.mk.inj e).2
              exact hc (ed ▸ hdS)
        have hBdry (x : Disk n) : a x ∈ K s ↔ ‖x.val‖ = 1 := by
          refine ⟨fun hx => ?_, fun hx => Or.inl (characteristic_boundary c x hx)⟩
          rcases (disk_norm_le n x).lt_or_eq with h | h
          · exact (hdisj (characteristic_interior c x h) hx).elim
          · exact h
        have hInt (x : Disk n) (hx : a x ∉ K s) : ‖x.val‖ < 1 :=
          lt_of_le_of_ne (disk_norm_le n x) (fun h => hx ((hBdry x).mpr h))
        have hinj : InjOn a (a ⁻¹' K s)ᶜ := by
          intro x hx y hy he
          let x' : OpenDisk n := ⟨x.val, by simpa only [Metric.mem_ball, dist_zero_right] using hInt x hx⟩
          let y' : OpenDisk n := ⟨y.val, by simpa only [Metric.mem_ball, dist_zero_right] using hInt y hy⟩
          have e : x' = y' := (CWStructure.interior_embedding n c).injective he
          exact Subtype.ext (congrArg (fun d : OpenDisk n => d.val) e)
        have hR : a ⁻¹' K s ⊆ puncturedDisk n := by
          intro x hx hy
          have hn := (hBdry x).mp hx
          change x.val = 0 at hy
          simp [hy] at hn
        exact ⟨ihs.1.union (isCompact_range a.continuous),
          locallyCoordinatized_attach p a ihs.1 ihs.2 (charts n c) hinj
            (puncturedDisk_isOpen n) hR (radialRetraction n)
            (fun x => (hBdry _).mpr (radial_norm n x))
            (fun x hx => radialRetraction_fixed n x ((hBdry _).mp hx))⟩
    let : Fintype (Cell B n) := Fintype.ofFinite _
    rw [skeleton_succ_cells]
    simpa [K] using hs Finset.univ

private theorem minimalRealization_localTransport
    (comparison : RealizationPullbackComparison.{u}) {M B : SSet.{u}}
    (q : M ⟶ B) [Fibration q] [SSet.Finite B] (hm : FiberwiseMinimal q) :
    ∀ x : realization.obj B, ∃ U : Set (realization.obj B),
      x ∈ U ∧ IsOpen U ∧ Nonempty (LocalTransport (realization.map q).hom U) := by
  let p := (realization.map q).hom
  let Y := realization.obj B
  obtain ⟨cw, cells, _⟩ := KTheoryFoundations.Topology.realizationCW B
  let : CWStructure Y := cw
  have cellData (n : ℕ) : ∃ e : Cell Y n ≃ B.nonDegenerate n,
      ∀ c : Cell Y n, ∃ h : Disk n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌,
        ∀ t, characteristic Y n c t = simplexMap (e c).val (h t) := cells n
  have cellFinite (n : ℕ) : Finite (Cell Y n) := Finite.of_equiv _ (cellData n).choose.symm
  have charts (n : ℕ) (c : Cell Y n) :
      ∃ F : TopCat.{u}, Nonempty (FiberCoordinates p (characteristic Y n c) F) := by
    obtain ⟨ce, hce⟩ := cellData n
    obtain ⟨h, hh⟩ := hce c
    let a : (Δ[n] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm (ce c).val
    obtain ⟨F, ⟨C⟩⟩ := realizedSimplexCoordinates comparison q hm n a
    let h' : C(Disk n, realization.obj (Δ[n] : SSet.{u})) :=
      (SSet.toTopSimplex.inv.app ⦋n⦌).hom.comp ⟨h, h.continuous⟩
    have e : (realization.map a).hom.comp h' = characteristic Y n c := by
      ext x
      exact (hh x).symm
    have hC := C.reparametrize h'
    rw [e] at hC
    exact ⟨F, ⟨hC⟩⟩
  obtain ⟨N, _⟩ := B.hasDimensionLT_of_finite
  have hN : skeletonLT Y N = univ := by
    ext y
    simp only [mem_univ, iff_true]
    have hy : y ∈ ⋃ (n : ℕ) (c : Cell Y n), openCell Y n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n, c, hy⟩ := by simpa only [Set.mem_iUnion] using hy
    have hdim : n < N :=
      B.dim_lt_of_nonDegenerate ((cellData n).choose c) N
    simp only [skeletonLT, Set.mem_iUnion]
    exact ⟨n, hdim, c, hy⟩
  have hLoc := (locallyCoordinatized_skeleton p cellFinite charts N).2
  rw [hN] at hLoc
  intro x
  obtain ⟨U, hx, _, ho, F, ⟨C⟩⟩ := hLoc x (mem_univ x)
  have hU : IsOpen U :=
    (_root_.Topology.IsInducing.subtypeVal.isQuotientMap_of_surjective
      (fun b : Y => ⟨⟨b, mem_univ b⟩, rfl⟩)).isOpen_preimage.mp ho
  exact ⟨U, hx, hU, ⟨C.localTransport⟩⟩

end RealizationCharts

/-- The realization of a fiberwise minimal Kan fibration lifts cube families
backward from time one, fixing the prescribed lift on the stationary boundary. -/
theorem minimalRealizationRelativeCubePathLifting :
    MinimalKanRealizationLiftingSpec.minimalRealizationRelativeCubePathLifting.{u} := by
  intro comparison support
  refine relativeLifting_of_finiteBases ?_ comparison support
  intro M B q _ _ hm d a b h₁ hbd
  obtain ⟨l, hl, hl₁, hstat⟩ := liftFromLocalTransport (realization.map q).hom
    (minimalRealization_localTransport comparison q hm) a b h₁
  exact ⟨l, hl, hl₁, fun x hx => hstat x (hbd x hx)⟩

end KTheoryFoundations.MinimalKanRealizationLifting
