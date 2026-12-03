import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCompletionHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.GroupCompletionHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PontryaginHomologyProducts
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationGammaModel
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory Convexity
open scoped Simplicial Topology DirectSum ZeroObject

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Exact.StabilizationCompletionHomology

open Specs.C07 TopologyModelSpec ReducedBarSpec StabilizationHomologySpec
open ReducedBarRealizationComparisonSpec (classifyingModel classifyingModelMap)
open PontryaginHomologySpec
open P202Specs.Topology (HasHomotopyInverse)

section Localization

open GroupCompletionHomologySpec (IsCentralLocalization componentDenominators)

section Degreewise

variable {A B : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [DirectSum.GRing A] [DirectSum.GRing B]

private theorem gradedMap_component
    (f : (⨁ n, A n) →+* (⨁ n, B n))
    (g : ∀ n, A n →+ B n)
    (hg : ∀ n a, f (DirectSum.of A n a) = DirectSum.of B n (g n a))
    (a : ⨁ n, A n) (n : ℕ) :
    (f a) n = g n (a n) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [hg]
    by_cases hi : n = i
    · subst i
      simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne, hi]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

/-- Denominator clearing in a graded localization restricts to homogeneous
classes when the denominators have degree zero. -/
theorem gradedLocalization_fractions
    (f : (⨁ n, A n) →+* (⨁ n, B n))
    (g : ∀ n, A n →+ B n)
    (hg : ∀ n a, f (DirectSum.of A n a) = DirectSum.of B n (g n a))
    (D : Submonoid (⨁ n, A n)) (h : IsCentralLocalization D f)
    (hD : ∀ d : D, ∃ z : A 0, (d : ⨁ n, A n) = DirectSum.of A 0 z)
    (n : ℕ) (y : B n) :
    ∃ (a : A n) (d : D),
      DirectSum.of B n y * f d = f (DirectSum.of A n a) := by
  obtain ⟨a, d, e⟩ := h.fractions (DirectSum.of B n y)
  obtain ⟨z, hz⟩ := hD d
  refine ⟨a n, d, ?_⟩
  rw [hz, hg, DirectSum.of_mul_of, hg]
  have C := congrArg (fun v : ⨁ n, B n ↦ v n) e
  rw [hz, hg, DirectSum.of_mul_of] at C
  let q : B n := GradedMonoid.GMul.mul y (g 0 z)
  change (DirectSum.of B n q) n = (f a) n at C
  rw [DirectSum.of_eq_same, gradedMap_component f g hg] at C
  exact congrArg (DirectSum.of B n) C

private abbrev leftAction {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] (z : ⨁ n, V n) (n : ℕ) (x : V n) : V n :=
  (z * DirectSum.of V n x) n

private theorem of_leftAction {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] {z : ⨁ n, V n} (hz : ∃ a : V 0, z = DirectSum.of V 0 a)
    (n : ℕ) (x : V n) :
    DirectSum.of V n (leftAction z n x) = z * DirectSum.of V n x := by
  obtain ⟨a, rfl⟩ := hz
  have proj {i j : ℕ} (h : i = j) (b : V i) :
      DirectSum.of V j (DirectSum.of V i b j) = DirectSum.of V i b := by
    subst j
    rw [DirectSum.of_eq_same]
  unfold leftAction
  rw [DirectSum.of_mul_of]
  exact proj (Nat.zero_add n) _

private theorem leftAction_component {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] {z : ⨁ n, V n} (hz : ∃ a : V 0, z = DirectSum.of V 0 a)
    (w : ⨁ n, V n) (n : ℕ) :
    (z * w) n = leftAction z n (w n) := by
  induction w using DirectSum.induction_on with
  | zero => simp [leftAction]
  | of i x =>
    by_cases h : n = i
    · subst i
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, show leftAction z n 0 = 0 by simp [leftAction]]
      rw [← of_leftAction hz i x]
      exact DirectSum.of_eq_of_ne _ _ _ h
  | add a b ha hb =>
    simp only [mul_add, DirectSum.add_apply, ha, hb, leftAction, map_add]

private theorem leftAction_bijective {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] {z : ⨁ n, V n} (hz : ∃ a : V 0, z = DirectSum.of V 0 a)
    (hunit : IsUnit z) (n : ℕ) : Function.Bijective (leftAction z n) := by
  obtain ⟨d, rfl⟩ := hunit
  constructor
  · intro x y e
    have h := congrArg (DirectSum.of V n) e
    rw [of_leftAction hz, of_leftAction hz] at h
    have h' := congrArg (fun a ↦ (↑d⁻¹ : ⨁ n, V n) * a) h
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h'
    exact DirectSum.of_injective (β := V) n h'
  · intro y
    refine ⟨((↑d⁻¹ : ⨁ n, V n) * DirectSum.of V n y) n, ?_⟩
    rw [← leftAction_component hz, ← mul_assoc, Units.mul_inv, one_mul, DirectSum.of_eq_same]

private theorem gradedLocalization_leftFractions
    (f : (⨁ n, A n) →+* (⨁ n, B n))
    (g : ∀ n, A n →+ B n)
    (hg : ∀ n a, f (DirectSum.of A n a) = DirectSum.of B n (g n a))
    (D : Submonoid (⨁ n, A n)) (h : IsCentralLocalization D f)
    (hD : ∀ d : D, ∃ z : A 0, (d : ⨁ n, A n) = DirectSum.of A 0 z)
    (n : ℕ) (y : B n) :
    ∃ (a : A n) (d : D), leftAction (f d) n y = g n a := by
  obtain ⟨a, d, hd⟩ := gradedLocalization_fractions f g hg D h hD n y
  refine ⟨a, d, ?_⟩
  obtain ⟨unit, hu⟩ := h.map_units d
  have hc : f d * f (DirectSum.of A n a) = f (DirectSum.of A n a) * f d := by
    rw [← map_mul, ← map_mul, h.central d]
  have e : (f d * DirectSum.of B n y) * f d = f (DirectSum.of A n a) * f d := by
    rw [mul_assoc, hd, hc]
  rw [← hu] at e
  have e' := congrArg (fun x ↦ x * (↑unit⁻¹ : ⨁ n, B n)) e
  simp only [mul_assoc, Units.mul_inv, mul_one] at e'
  have e'' := congrArg (fun x : ⨁ n, B n ↦ x n) e'
  rw [hg, DirectSum.of_eq_same] at e''
  rw [← hu]
  exact e''

end Degreewise

open GroupCompletionHomologySpec (CommutativeMonoidalSpace monoidSpace)

/-- Every product of component classes is homogeneous of degree zero. -/
theorem componentDenominators_homogeneous (M : CommutativeMonoidalSpace.{u})
    [DirectSum.GRing (H (monoidSpace M))] (d : componentDenominators M) :
    ∃ z : H (monoidSpace M) 0,
      (d : ⨁ n, H (monoidSpace M) n) = DirectSum.of (H (monoidSpace M)) 0 z := by
  classical
  let A := H (monoidSpace M)
  let S : Submonoid (⨁ n, A n) :=
    { carrier := Set.range (DirectSum.of A 0)
      one_mem' := ⟨GradedMonoid.GOne.one, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨GradedMonoid.GMul.mul x y, (DirectSum.of_mul_of x y).symm⟩ }
  have hS : componentDenominators M ≤ S := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨pointClass _ x, rfl⟩
  have hd : (d : ⨁ n, A n) ∈ S := hS d.property
  obtain ⟨z, hz⟩ := hd
  exact ⟨z, hz.symm⟩

/-- An equivariant comparison that extends the common map is bijective
when both targets have denominator clearing and fractions. -/
private theorem localizationComparison_bijective
    {A B C D : Type u} (i : A → B) (j : A → C) (q : B → C)
    (a : D → A → A) (b : D → B → B) (c : D → C → C)
    (hi : ∀ d x, i (a d x) = b d (i x))
    (hcomm : ∀ d d' x, b d (b d' x) = b d' (b d x))
    (hq : ∀ d y, q (b d y) = c d (q y)) (hij : ∀ x, q (i x) = j x)
    (hb : ∀ d, Function.Bijective (b d)) (hc : ∀ d, Function.Injective (c d))
    (hB : ∀ y, ∃ x d, b d y = i x) (hC : ∀ z, ∃ x d, c d z = j x)
    (hclear : ∀ ⦃x x'⦄, j x = j x' → ∃ d, a d x = a d x') :
    Function.Bijective q := by
  constructor
  · intro y y' he
    obtain ⟨x, d, hd⟩ := hB y
    obtain ⟨x', d', hd'⟩ := hB y'
    have h₁ : b d' (b d y) = i (a d' x) := by rw [hd, hi]
    have h₂ : b d (b d' y') = i (a d x') := by rw [hd', hi]
    have h₃ : j (a d' x) = c d' (c d (q y)) := by rw [← hij, ← h₁, hq, hq]
    rw [hcomm] at h₂
    have h₄ : j (a d x') = c d' (c d (q y')) := by rw [← hij, ← h₂, hq, hq]
    obtain ⟨e, h⟩ := hclear (h₃.trans (by rw [he, ← h₄]))
    apply (hb d).1
    apply (hb d').1
    apply (hb e).1
    rw [h₁, h₂, ← hi, ← hi, h]
  · intro z
    obtain ⟨x, d, hd⟩ := hC z
    obtain ⟨y, hy⟩ := (hb d).2 (i x)
    exact ⟨y, hc d (by rw [← hq, hy, hij, hd])⟩

end Localization


section Homology

open SimplicialHomologySpec (singularHomology)
open private normalizedIntegralLiftIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
open private realizationIso from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private realizedNerveMap_vertex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private abbrev integralCoefficients : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

private def singularCoefficientIso (n : ℕ) :
    integralHomology (n : ℤ) ≅ (singularHomology ℤ n).obj integralCoefficients :=
  Topology.normalizedSingularHomologyIso n ≪≫
    Functor.isoWhiskerLeft TopCat.toSSet
      (Functor.isoWhiskerRight normalizedIntegralLiftIso
        (HomologicalComplex.homologyFunctor _ _ n))

private def classifyingTopologyIso :
    classifyingSpace.{u,u} ⋙ kifyFunctor ≅ classifyingSpace :=
  NatIso.ofComponents (fun C ↦ realizationIso (nerve C)) (by
    intro X Y f
    ext x
    rfl)

private def classifyingCoefficientIso (n : ℕ) :
    (classifyingSpace.{u,u} ⋙ kifyFunctor) ⋙ integralHomology (n : ℤ) ≅
      classifyingHomology integralCoefficients n :=
  Functor.isoWhiskerRight classifyingTopologyIso _ ≪≫
    Functor.isoWhiskerLeft classifyingSpace (singularCoefficientIso n)

private theorem Hmap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (a : H X n) : Hmap (f ≫ g) n a = Hmap g n (Hmap f n a) := by
  exact CategoryTheory.congr_fun ((integralHomology (n : ℤ)).map_comp f g) a

private theorem integralHomology_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℤ) :
    (integralHomology n).map f = (integralHomology n).map g :=
  (P202.PrismHomotopy.homology ℤ ℤ h.some n).1

private theorem Hmap_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℕ) : Hmap f n = Hmap g n :=
  integralHomology_homotopic h n

private theorem integralHomology_homotopyInverse {X Y : TopCat.{u}} {f : X ⟶ Y}
    (h : HasHomotopyInverse f.hom) (n : ℤ) :
    IsIso ((integralHomology n).map f) := by
  obtain ⟨g, hfg, hgf⟩ := h
  let m : Y ⟶ X := TopCat.ofHom g
  let F := integralHomology.{u} n
  exact ⟨⟨F.map m,
    (F.map_comp f m).symm.trans ((integralHomology_homotopic hfg n).trans (F.map_id X)),
    (F.map_comp m f).symm.trans ((integralHomology_homotopic hgf n).trans (F.map_id Y))⟩⟩

private theorem integralHomology_negative (X : TopCat.{u}) (n : ℤ) (hn : n < 0) :
    IsZero ((integralHomology n).obj X) := by
  open P202Specs.SingularChains in
  exact ((complex ℤ ℤ X).extend_exactAt (degreeEmbedding 0) n (by
    intro j
    change 0 + (j : ℤ) ≠ n
    omega)).isZero_homology

private theorem classifyingModelMap_comp {C D E : Type u} [SmallCategory C]
    [SmallCategory D] [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    classifyingModelMap (F ⋙ G) = classifyingModelMap F ≫ classifyingModelMap G :=
  (classifyingSpace ⋙ kifyFunctor).map_comp F.toCatHom G.toCatHom

private theorem classifyingModelMap_id (C : Type u) [SmallCategory C] :
    classifyingModelMap (𝟭 C) = 𝟙 _ :=
  (classifyingSpace ⋙ kifyFunctor).map_id (Cat.of C)

private theorem classifyingModelMap_homotopyInverse {C D : Type u} [SmallCategory C]
    [SmallCategory D] (F : C ⥤ D) [F.IsEquivalence] :
    HasHomotopyInverse (classifyingModelMap F).hom := by
  let e := F.asEquivalence
  refine ⟨(classifyingModelMap e.inverse).hom, ?_, ?_⟩
  · have h := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy e.unitIso.inv
    rw [classifyingModelMap_comp, classifyingModelMap_id] at h
    exact h
  · have h := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy e.counitIso.hom
    rw [classifyingModelMap_comp, classifyingModelMap_id] at h
    exact h

private abbrev modelVertex {C : Type u} [SmallCategory C] (x : C) : classifyingModel C :=
  classifyingVertex x

private theorem classifyingModelMap_vertex {C D : Type u} [SmallCategory C]
    [SmallCategory D] (F : C ⥤ D) (x : C) :
    classifyingModelMap F (modelVertex x) = modelVertex (F.obj x) :=
  realizedNerveMap_vertex F x

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem classifyingModelMap_const {C D : Type u} [SmallCategory C]
    [SmallCategory D] (d : D) :
    (classifyingModelMap ((Functor.const C).obj d)).hom =
      ContinuousMap.const _ (modelVertex d) := by
  let b : (nerve D) _⦋0⦌ := nerveEquiv.symm d
  have he : nerveMap ((Functor.const C).obj d) = SSet.const b := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro i j f
    change 𝟙 d = 𝟙 d ≫ 𝟙 d ≫ 𝟙 d
    simp
  ext x : 1
  change realization.map (nerveMap ((Functor.const C).obj d)) x = vertex b
  rw [he]
  exact realizationMap_const b x

open private realizationChart realizationChart_map realizationChart_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem joined_modelVertex {C : Type u} [SmallCategory C] (x : classifyingModel C) :
    ∃ c : C, Joined (modelVertex c) x := by
  let k := realizationIso (nerve C)
  obtain ⟨n, s, t, hs⟩ := Topology.exists_simplexMap_eq (nerve C) (k.hom x)
  let a : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  let t₀ : StdSimplex ℝ (Fin (⦋0⦌.len + 1)) := StdSimplex.single 0
  let s₀ := (nerve C).map a.op s
  have h₀ : s₀ = nerveEquiv.symm (s.obj 0) := nerveEquiv.injective rfl
  have hc : realizationChart s (t₀.map a) = classifyingVertex (s.obj 0) := by
    calc
      _ = realizationChart (X := nerve C) s₀ t₀ :=
        (realizationChart_map (X := nerve C) a s t₀).symm
      _ = realizationChart (X := nerve C) (nerveEquiv.symm (s.obj 0)) t₀ :=
        congrArg (fun z ↦ realizationChart (X := nerve C) z t₀) h₀
      _ = _ := realizationChart_zero _ _
  obtain ⟨γ⟩ := PathConnectedSpace.joined (t₀.map a) t.down
  refine ⟨s.obj 0, ?_⟩
  have h : Joined (classifyingVertex (s.obj 0)) (k.hom x) := by
    rw [← hc, ← hs]
    exact ⟨γ.map (realizationChart s).continuous⟩
  simpa only [show k.inv (classifyingVertex (s.obj 0)) = modelVertex (s.obj 0) from rfl,
    show k.inv (k.hom x) = x from rfl] using h.map k.inv.hom.continuous

end Homology

section CoherentEdges

open MonoidalString
open P202Specs.AlexanderWhitney (productMap)

variable {C D : Type u} [SmallCategory C] [MonoidalCategory C] [SmallCategory D]

private abbrev shortEdge (C : Type u) [SmallCategory C] [MonoidalCategory C] (i : Fin 2) :=
  MonoidalString.restrict (C := C) (SimplexCategory.mkOfSucc i)

private abbrev longEdge (C : Type u) [SmallCategory C] [MonoidalCategory C] :=
  MonoidalString.restrict (C := C) (SimplexCategory.δ (1 : Fin 3))

private abbrev rowEvaluation (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    row (monoidalCategoryBar C) 1 ⟶ classifyingModel C :=
  classifyingModelMap (evalOne C)

private def labels (a : C) : C ⥤ (Fin 2 → C) :=
  Functor.pi' (Fin.cases ((Functor.const C).obj a) (fun _ ↦ 𝟭 C))

private def twoEdgeFamily (a : C) : C ⥤ MonoidalString C ⦋2⦌ :=
  labels a ⋙ (segalEquivalence C 2).inverse

private def familyEdgeIso (a : C) (i : Fin 2) :
    twoEdgeFamily a ⋙ shortEdge C i ⋙ evalOne C ≅
      Fin.cases ((Functor.const C).obj a) (fun _ ↦ 𝟭 C) i := by
  let e := segalEquivalence C 2
  let p := Pi.eval (fun _ : Fin 2 ↦ C) i
  have h : shortEdge C i ⋙ evalOne C = e.functor ⋙ p := by
    fin_cases i <;> rfl
  rw [h]
  exact CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.isoWhiskerLeft (labels a) e.counitIso) p

private abbrev familyTensor (a : C) : C ⥤ C where
  obj x := ((twoEdgeFamily a).obj x).obj (Fin.castSucc_le_succ (0 : Fin 2)) ⊗
    ((twoEdgeFamily a).obj x).obj (Fin.castSucc_le_succ (1 : Fin 2))
  map f := (Hom.app ((twoEdgeFamily a).map f) (Fin.castSucc_le_succ (0 : Fin 2))) ⊗ₘ
    (Hom.app ((twoEdgeFamily a).map f) (Fin.castSucc_le_succ (1 : Fin 2)))
  map_id x := by rw [CategoryTheory.Functor.map_id]; simp
  map_comp f g := by rw [CategoryTheory.Functor.map_comp]; simp [tensorHom_comp_tensorHom]

private def familyMiddleIso (a : C) :
    twoEdgeFamily a ⋙ longEdge C ⋙ evalOne C ≅ tensorLeft a := by
  let h₀ := Fin.castSucc_le_succ (0 : Fin 2)
  let h₁ := Fin.castSucc_le_succ (1 : Fin 2)
  let e : familyTensor a ≅ twoEdgeFamily a ⋙ longEdge C ⋙ evalOne C :=
    NatIso.ofComponents (fun x ↦ by
      let X := (twoEdgeFamily a).obj x
      letI := X.join_iso h₀ h₁
      exact asIso (X.join h₀ h₁))
      (by
        intro x y f
        exact Hom.join_comm ((twoEdgeFamily a).map f) h₀ h₁)
  refine e.symm ≪≫ NatIso.ofComponents (fun x ↦
    (familyEdgeIso a 0).app x ⊗ᵢ (familyEdgeIso a 1).app x) ?_
  intro x y f
  change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) = (_ ⊗ₘ _) ≫ (a ◁ f)
  rw [← id_tensorHom]
  erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  exact congrArg₂ (fun f g ↦ f ⊗ₘ g)
    ((familyEdgeIso a 0).hom.naturality f) ((familyEdgeIso a 1).hom.naturality f)

private def comparisonWithFirstRowLift (F : D ⥤ MonoidalString C ⦋1⦌) (G : D ⥤ C)
    (e : F ⋙ evalOne C ≅ G) : F ≅ G ⋙ firstRowLift C := by
  let k := evalOne C
  letI : k.Full := (inferInstance : (firstRowEquivalence C).functor.Full)
  letI : k.Faithful := (inferInstance : (firstRowEquivalence C).functor.Faithful)
  let iso : F ⋙ k ≅ (G ⋙ firstRowLift C) ⋙ k :=
    e ≪≫ (G.rightUnitor).symm ≪≫ CategoryTheory.Functor.isoWhiskerLeft G (firstRowLiftIso C).symm
  exact CategoryTheory.Functor.fullyFaithfulCancelRight k iso

private def classifyingUnitMap (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    classifyingModel C ⟶ completedSpace (monoidalCategoryBar C) :=
  @TopCat.ofHom (classifyingModel C) (completedSpace (monoidalCategoryBar C))
    (classifyingModel C).str (completedSpace (monoidalCategoryBar C)).str
    (monoidalClassifyingUnit C)

private theorem completionAfterEvaluation (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (monoidalCategoryUnit C).Homotopic
      ((monoidalClassifyingUnit C).comp (rowEvaluation C).hom) := by
  have h := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy
    (comparisonWithFirstRowLift (𝟭 (MonoidalString C ⦋1⦌)) (evalOne C)
      (Functor.leftUnitor _)).hom
  rw [classifyingModelMap_id, classifyingModelMap_comp] at h
  change (ContinuousMap.id (row (monoidalCategoryBar C) 1)).Homotopic
    ((monoidalFirstRowComparison C).hom.comp (rowEvaluation C).hom) at h
  exact (ContinuousMap.Homotopic.refl (monoidalCategoryUnit C)).comp h

private theorem productInput_natural {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows) :
    (realizedRowsMap f).app (op ⦋2⦌) ≫ productInput Y =
      productInput X ≫ productMap ((realizedRowsMap f).app (op ⦋1⦌))
        ((realizedRowsMap f).app (op ⦋1⦌)) := by
  ext x : 1
  exact Prod.ext
    (ConcreteCategory.congr_hom ((realizedRowsMap f).naturality
      (SimplexCategory.mkOfSucc (0 : Fin 2)).op).symm x)
    (ConcreteCategory.congr_hom ((realizedRowsMap f).naturality
      (SimplexCategory.mkOfSucc (1 : Fin 2)).op).symm x)

private theorem productOutput_natural {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows) :
    (realizedRowsMap f).app (op ⦋2⦌) ≫ productOutput Y =
      productOutput X ≫ (realizedRowsMap f).app (op ⦋1⦌) :=
  ((realizedRowsMap f).naturality (SimplexCategory.δ (1 : Fin 3)).op).symm

private theorem familyShort_homotopy (a : C) :
    (classifyingModelMap (twoEdgeFamily a) ≫ productInput (monoidalCategoryBar C) ≫
      productMap (rowEvaluation C) (rowEvaluation C)).hom.Homotopic
      (sliceLeft (modelVertex a)).hom := by
  have h₀ := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy (familyEdgeIso a 0).hom
  have h₁ := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy (familyEdgeIso a 1).hom
  change ContinuousMap.Homotopic _ (classifyingModelMap ((CategoryTheory.Functor.const C).obj a)).hom at h₀
  change ContinuousMap.Homotopic _ (classifyingModelMap (𝟭 C)).hom at h₁
  rw [classifyingModelMap_comp, classifyingModelMap_comp, classifyingModelMap_const] at h₀
  rw [classifyingModelMap_comp, classifyingModelMap_comp, classifyingModelMap_id] at h₁
  exact h₀.prodMk h₁

private theorem familyLong_homotopy (a : C) :
    (classifyingModelMap (twoEdgeFamily a) ≫ productOutput (monoidalCategoryBar C) ≫
      rowEvaluation C).hom.Homotopic (classifyingModelMap (tensorLeft a)).hom := by
  have h := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy (familyMiddleIso a).hom
  rwa [classifyingModelMap_comp, classifyingModelMap_comp] at h

private theorem homotopyInverse_product {X X' Y Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : HasHomotopyInverse f.hom) (hg : HasHomotopyInverse g.hom) :
    HasHomotopyInverse (productMap f g).hom := by
  obtain ⟨i, hi, hi'⟩ := hf
  obtain ⟨j, hj, hj'⟩ := hg
  exact ⟨i.prodMap j, hi.prodMap hj, hi'.prodMap hj'⟩

private theorem homotopyInverse_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : HasHomotopyInverse f.hom) (hg : HasHomotopyInverse g.hom) :
    HasHomotopyInverse (f ≫ g).hom := by
  obtain ⟨i, hi, hi'⟩ := hf
  obtain ⟨j, hj, hj'⟩ := hg
  refine ⟨i.comp j, ?_, ?_⟩
  · have h := (ContinuousMap.Homotopic.refl i).comp (hj.comp (ContinuousMap.Homotopic.refl f.hom))
    exact h.trans hi
  · have h := (ContinuousMap.Homotopic.refl g.hom).comp (hi'.comp (ContinuousMap.Homotopic.refl j))
    exact h.trans hj'

end CoherentEdges

section Translation

open P202Specs.AlexanderWhitney (productMap)
open private regrade_Hmap of_regrade from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PontryaginHomologyProducts

private theorem leftAction_point {A : TopCat.{u}} [DirectSum.GRing (H A)]
    (a : H A 0) (n : ℕ) (b : H A n) :
    leftAction (DirectSum.of (H A) 0 a) n b =
      regrade (Nat.zero_add n) (GradedMonoid.GMul.mul a b) := by
  unfold leftAction
  rw [DirectSum.of_mul_of, ← of_regrade (Nat.zero_add n), DirectSum.of_eq_same]

private theorem const_homotopic_of_joined {X Y : TopCat.{u}} {x y : Y} (h : Joined x y) :
    (ContinuousMap.const X x).Homotopic (ContinuousMap.const X y) := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.toContinuousMap.comp ContinuousMap.fst, fun _ ↦ p.source, fun _ ↦ p.target⟩⟩

private abbrev comparisonOnFirstRow {X : ReducedSimplicialBar.{u}} {C : Type u}
    [SmallCategory C] [MonoidalCategory C] (f : X.rows ⟶ (monoidalCategoryBar C).rows) :
    monoidSpace X ⟶ classifyingModel C :=
  (realizedRowsMap f).app (op ⦋1⦌) ≫ rowEvaluation C

private theorem sourceTranslation {X : ReducedSimplicialBar.{u}} {C : Type u}
    [SmallCategory C] [MonoidalCategory C] (f : X.rows ⟶ (monoidalCategoryBar C).rows)
    (he : HasHomotopyInverse (comparisonOnFirstRow f).hom)
    [r : DirectSum.GRing (H (monoidSpace X))] (hr : IsSourcePontryagin X r)
    (n : ℕ) (h₂ : IsIso (Hmap ((realizedRowsMap f).app (op ⦋2⦌)) n))
    (x : monoidSpace X) (a : C) (hp : Joined ((comparisonOnFirstRow f) x) (modelVertex a))
    (b : H (monoidSpace X) n) :
    Hmap (comparisonOnFirstRow f) n
        (leftAction (DirectSum.of (H (monoidSpace X)) 0 (pointClass _ x)) n b) =
      Hmap (classifyingModelMap (tensorLeft a)) n (Hmap (comparisonOnFirstRow f) n b) := by
  let e := comparisonOnFirstRow f
  let q := (realizedRowsMap f).app (op ⦋2⦌)
  let Y := monoidalCategoryBar C
  let fam : classifyingModel C ⟶ row Y 2 := classifyingModelMap (twoEdgeFamily a)
  let b' := Hmap e n b
  letI : IsIso (Hmap q n) := h₂
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (Hmap q n)).2 (Hmap fam n b')
  have hout : q ≫ productOutput Y ≫ rowEvaluation C = productOutput X ≫ e := by
    rw [← Category.assoc, productOutput_natural, Category.assoc]
  have hin : q ≫ productInput Y ≫ productMap (rowEvaluation C) (rowEvaluation C) =
      productInput X ≫ productMap e e := by
    rw [← Category.assoc, productInput_natural, Category.assoc]
    congr 1
  have hshort : (fam ≫ productInput Y ≫
      productMap (rowEvaluation C) (rowEvaluation C)).hom.Homotopic
      (sliceLeft (e x)).hom := by
    have h := familyShort_homotopy a
    have h' := (const_homotopic_of_joined (X := classifyingModel C) hp.symm).prodMk
      (ContinuousMap.Homotopic.refl (ContinuousMap.id (classifyingModel C)))
    exact h.trans h'
  haveI : IsIso (Hmap (productMap e e) n) :=
    integralHomology_homotopyInverse (homotopyInverse_product e e he he) n
  have hc' : Hmap (productInput X) n c = Hmap (sliceLeft x) n b := by
    apply (ConcreteCategory.bijective_of_isIso (Hmap (productMap e e) n)).1
    have hslice : sliceLeft x ≫ productMap e e = e ≫ sliceLeft (e x) := by
      ext y : 1
      rfl
    calc
      _ = Hmap (q ≫ productInput Y ≫ productMap (rowEvaluation C) (rowEvaluation C)) n c := by
        rw [hin, Hmap_comp]
      _ = Hmap (fam ≫ productInput Y ≫ productMap (rowEvaluation C) (rowEvaluation C)) n b' := by
        rw [Hmap_comp q, hc, Hmap_comp fam]
      _ = Hmap (sliceLeft (e x)) n b' :=
        CategoryTheory.congr_fun (integralHomology_homotopic hshort n) b'
      _ = _ := by rw [show b' = Hmap e n b from rfl, ← Hmap_comp, ← hslice, Hmap_comp]
  let c' := regrade (Nat.zero_add n).symm c
  have hcc : Hmap (productInput X) (0 + n) c' = cross 0 n (pointClass _ x) b := by
    have key {i j : ℕ} (h : i = j) (x : H (P202Specs.AlexanderWhitney.productSpace
        (monoidSpace X) (monoidSpace X)) i) : regrade h.symm (regrade h x) = x := by
      subst j
      rfl
    change Hmap (productInput X) (0 + n) (regrade _ c) = _
    rw [← regrade_Hmap, hc', ← PontryaginHomology.crossPointLeft, key]
  obtain ⟨_, _, hmulProof⟩ := hr.2 0 n (pointClass _ x) b
  have hmul := hmulProof c' hcc
  rw [leftAction_point, hmul, regrade_Hmap]
  have hcc' : regrade (Nat.zero_add n) c' = c := by
    have key {i j : ℕ} (h : i = j) (x : H (row X 2) j) :
        regrade h (regrade h.symm x) = x := by
      subst j
      rfl
    exact key (Nat.zero_add n) c
  rw [hcc', ← Hmap_comp, ← hout, Hmap_comp q, hc, ← Hmap_comp fam]
  exact CategoryTheory.congr_fun (integralHomology_homotopic (familyLong_homotopy a) n) b'

private abbrev loopTranslation (X : ReducedSimplicialBar.{u}) (p : completedSpace X) :
    completedSpace X ⟶ completedSpace X :=
  sliceLeft p ≫ loopProduct X

private theorem loopTranslation_homotopic {X : ReducedSimplicialBar.{u}}
    {p q : completedSpace X} (h : Joined p q) :
    (loopTranslation X p).hom.Homotopic (loopTranslation X q).hom :=
  (ContinuousMap.Homotopic.refl (loopProduct X).hom).comp
    ((const_homotopic_of_joined h).prodMk (ContinuousMap.Homotopic.refl (ContinuousMap.id _)))

private theorem loopPoint_mul (X : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (completedSpace X))] (hr : IsLoopPontryagin X r)
    (p : completedSpace X) (n : ℕ) (b : H (completedSpace X) n) :
    leftAction (DirectSum.of (H (completedSpace X)) 0 (pointClass _ p)) n b =
      Hmap (loopTranslation X p) n b := by
  rw [leftAction_point, hr.2, regrade_Hmap, PontryaginHomology.crossPointLeft, Hmap_comp]

private theorem loopTranslation_natural {X Y : ReducedSimplicialBar.{u}}
    (f : X.rows ⟶ Y.rows) (p : completedSpace X) :
    let k : completedSpace X ⟶ completedSpace Y :=
      TopCat.ofHom (completionMap (realizedRowsMap f)).map
    loopTranslation X p ≫ k = k ≫ loopTranslation Y (k p) := by
  intro k
  ext q t
  change (basedRealizeMap (realizedRowsMap f)).map ((p.trans q) t) =
    (((completionMap (realizedRowsMap f)).map p).trans
      ((completionMap (realizedRowsMap f)).map q)) t
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

open private edgeUnit from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.GroupCompletionHomology in
private theorem classifyingUnit_translation {C : Type u} [SmallCategory C] [MonoidalCategory C]
    (a : C) :
    let X := monoidalCategoryBar C
    let d : classifyingModel C ⟶ completedSpace X := classifyingUnitMap C
    (classifyingModelMap (tensorLeft a) ≫ d).hom.Homotopic
      (d ≫ loopTranslation X (d (modelVertex a))).hom := by
  intro X d
  let e := rowEvaluation C
  let k := edgeUnit X
  let fam := classifyingModelMap (twoEdgeFamily a)
  let p := productInput X
  let m := productOutput X
  have H := GroupCompletionHomology.completionMultiplication X
  have he : k.hom.Homotopic (e ≫ d).hom := completionAfterEvaluation C
  have hl : (fam ≫ m ≫ k).hom.Homotopic (classifyingModelMap (tensorLeft a) ≫ d).hom := by
    exact ((he.comp (ContinuousMap.Homotopic.refl (fam ≫ m).hom))).trans
      ((ContinuousMap.Homotopic.refl d.hom).comp (familyLong_homotopy a))
  have hs := (he.prodMap he).comp (ContinuousMap.Homotopic.refl (fam ≫ p).hom)
  have hp := (ContinuousMap.Homotopic.refl (productMap d d).hom).comp (familyShort_homotopy a)
  have hr := (ContinuousMap.Homotopic.refl (loopProduct X).hom).comp (hs.trans hp)
  exact hl.symm.trans ((H.comp (ContinuousMap.Homotopic.refl fam.hom)).trans hr)

end Translation

section Addition

open Specs.C07.Slots

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem tensorLeft_core [M : MonoidalCategory (Core E)]
    (hM : M.toMonoidalCategoryStruct = coreSumStruct) (T : E) :
    tensorLeft (⟨T⟩ : Core E) = addCore T := by
  cases M
  dsimp only at hM
  subst_vars
  rfl

private def fractionTranslationIso [N : MonoidalCategory (Fractions E)]
    (hN : N.toMonoidalCategoryStruct = sumStruct) (T : E) :
    tensorLeft ((inclusion (E := E)).obj ⟨T⟩) ≅ secondTranslation T := by
  cases N
  dsimp only at hN
  subst_vars
  let e (X : Fractions E) (b : Bool) :
      (sumObj (Specs.C07.pair 0 T) X).obj b ≅ ((secondTranslation T).obj X).obj b :=
    match b with
    | false => leftUnit (X.obj false)
    | true => Iso.refl _
  refine NatIso.ofComponents (fun X ↦ slotIso (e X)) ?_
  intro X Y f
  induction f using Quotient.ind with
  | _ r =>
    let p : Fractions E := Specs.C07.pair 0 T
    let i : Rep p p := isoRep (fun b ↦ Iso.refl (p.obj b))
    change arrow (sumRep i r) ≫ isoArrow (e Y) =
      isoArrow (e X) ≫ arrow (translateRep T id r)
    rw [post_iso, pre_iso]
    apply arrow_eq_iff.mpr
    refine ⟨leftUnit r.summand, fun b ↦ ?_⟩
    cases b
    · change biprod.map (leftUnit r.summand).hom (𝟙 _) ≫
          (biprod.mapIso (Iso.refl _) (leftUnit (X.obj false)) ≪≫ r.leg false).hom =
        ((middleIso _ _ _ _ ≪≫ biprod.mapIso (leftUnit _ ≪≫ Iso.refl (0 : E))
          (r.leg false)) ≪≫ leftUnit (Y.obj false)).hom
      simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id, biprod.mapIso_hom,
        leftUnit_hom, middleIso, middleHom]
      repeat' apply biprod.hom_ext'
      all_goals try exact (isZero_zero _).eq_of_src _ _
      all_goals simp [Category.assoc]
    · change biprod.map (leftUnit r.summand).hom (𝟙 _) ≫
          (biprod.mapIso (Iso.refl _) (Iso.refl _) ≪≫
            (swapSummands r.summand T (X.obj true) ≪≫
              biprod.mapIso (Iso.refl T) (r.leg true))).hom =
        ((middleIso _ _ _ _ ≪≫ biprod.mapIso (leftUnit T ≪≫ Iso.refl T)
          (r.leg true)) ≪≫ Iso.refl _).hom
      simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id,
        biprod.mapIso_hom, leftUnit_hom, map_id_id, middleIso, middleHom, swapSummands, swapHom]
      repeat' apply biprod.hom_ext'
      all_goals try exact (isZero_zero _).eq_of_src _ _
      all_goals simp [Category.assoc]

end Addition

section CompareLocalizations

open GroupCompletionHomologySpec (IsCentralLocalization)

variable {A B : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [DirectSum.GRing A] [DirectSum.GRing B]

private theorem leftAction_mul {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] (z w : ⨁ n, V n) (hw : ∃ a : V 0, w = DirectSum.of V 0 a)
    (n : ℕ) (x : V n) :
    leftAction (z * w) n x = leftAction z n (leftAction w n x) := by
  unfold leftAction
  rw [show DirectSum.of V n ((w * DirectSum.of V n x) n) = w * DirectSum.of V n x
    from of_leftAction hw n x, mul_assoc]

private theorem leftAction_one {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [DirectSum.GRing V] (n : ℕ) (x : V n) : leftAction 1 n x = x := by
  simp [leftAction]

variable {R : Type u} [CommSemiring R] {P Q : Type u}
  [AddCommMonoid P] [AddCommMonoid Q] [Module R P] [Module R Q]

private def Compatible
    (f : (⨁ n, A n) →+* (⨁ n, B n)) (n : ℕ)
    (e : A n → P) (q : B n → Q) (d : ⨁ n, A n) (s : R) : Prop :=
  (∀ x, e (leftAction d n x) = s • e x) ∧
    ∀ y, q (leftAction (f d) n y) = s • q y

private theorem compatible_one
    (f : (⨁ n, A n) →+* (⨁ n, B n)) (n : ℕ)
    (e : A n → P) (q : B n → Q) : Compatible f n e q 1 (1 : R) := by
  constructor
  · intro x; rw [leftAction_one, one_smul]
  · intro y; rw [map_one, leftAction_one, one_smul]

private theorem compatible_mul
    (f : (⨁ n, A n) →+* (⨁ n, B n)) (n : ℕ)
    (e : A n → P) (q : B n → Q) {d d' : ⨁ n, A n} {s s' : R}
    (h : Compatible f n e q d (s : R)) (h' : Compatible f n e q d' s')
    (hd' : ∃ a : A 0, d' = DirectSum.of A 0 a)
    (hf' : ∃ b : B 0, f d' = DirectSum.of B 0 b) :
    Compatible f n e q (d * d') (s * s') := by
  constructor
  · intro x
    rw [leftAction_mul _ _ hd', h.1, h'.1, mul_smul]
  · intro y
    rw [map_mul, leftAction_mul _ _ hf', h.2, h'.2, mul_smul]

private theorem compatible_all
    (f : (⨁ n, A n) →+* (⨁ n, B n))
    (g : ∀ n, A n →+ B n) (hg : ∀ n a, f (DirectSum.of A n a) = DirectSum.of B n (g n a))
    (L : Set (⨁ n, A n)) (S : Submonoid R)
    (hD : ∀ d ∈ Submonoid.closure L, ∃ z : A 0, d = DirectSum.of A 0 z)
    (n : ℕ) (e : A n → P) (q : B n → Q)
    (hL : ∀ d ∈ L, ∃ s : S, Compatible f n e q d (s : R)) :
    ∀ d ∈ Submonoid.closure L, ∃ s : S, Compatible f n e q d (s : R) := by
  intro d hd
  induction hd using Submonoid.closure_induction with
  | mem d hd => exact hL d hd
  | one => exact ⟨1, compatible_one f n e q⟩
  | mul d d' hd hd' ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := ih'
    obtain ⟨z, hz⟩ := hD d' hd'
    have hz' : f d' = DirectSum.of B 0 (g 0 z) := by rw [hz, hg]
    exact ⟨s * s', compatible_mul f n e q hs hs' ⟨z, hz⟩ ⟨_, hz'⟩⟩

private theorem gradedComparison_bijective
    (f : (⨁ n, A n) →+* (⨁ n, B n))
    (g : ∀ n, A n →+ B n)
    (hg : ∀ n a, f (DirectSum.of A n a) = DirectSum.of B n (g n a))
    (D : Submonoid (⨁ n, A n)) (h : IsCentralLocalization D f)
    (hD : ∀ d : D, ∃ z : A 0, (d : ⨁ n, A n) = DirectSum.of A 0 z)
    (S : Submonoid R) (j : P →ₗ[R] Q) (hj : IsLocalizedModule S j)
    (n : ℕ) (e : A n ≃ P) (q : B n → Q)
    (heq : ∀ x, q (g n x) = j (e x))
    (hs : ∀ d : D, ∃ s : S, Compatible f n e q d (s : R))
    (hd : ∀ s : S, ∃ d : D, Compatible f n e q d (s : R)) :
    Function.Bijective q := by
  let I := {p : D × S // Compatible f n e q p.1 (p.2 : R)}
  let a (d : I) := leftAction (d.val.1 : ⨁ n, A n) n
  let b (d : I) := leftAction (f d.val.1) n
  let c (d : I) (y : Q) := (d.val.2 : R) • y
  have homogeneous (d : D) : ∃ z : B 0, f d = DirectSum.of B 0 z := by
    obtain ⟨z, hz⟩ := hD d
    exact ⟨g 0 z, hz ▸ hg 0 z⟩
  apply localizationComparison_bijective (g n) (fun x ↦ j (e x)) q a b c
  · intro d x
    have hx := f.congr_arg (of_leftAction (hD d.val.1) n x)
    rw [hg, map_mul, hg, ← of_leftAction (homogeneous d.val.1)] at hx
    exact DirectSum.of_injective (β := B) n hx
  · intro d d' y
    change leftAction (f d.val.1) n (leftAction (f d'.val.1) n y) =
      leftAction (f d'.val.1) n (leftAction (f d.val.1) n y)
    rw [← leftAction_mul _ _ (homogeneous d'.val.1),
      ← leftAction_mul _ _ (homogeneous d.val.1), ← map_mul, ← map_mul, h.central d.val.1]
  · intro d y
    exact d.property.2 y
  · exact heq
  · intro d
    exact leftAction_bijective (homogeneous d.val.1) (h.map_units d.val.1) n
  · intro d
    exact ((Module.End.isUnit_iff _).mp (hj.map_units d.val.2)).1
  · intro y
    obtain ⟨x, d, hxy⟩ := gradedLocalization_leftFractions f g hg D h hD n y
    obtain ⟨s, hds⟩ := hs d
    exact ⟨x, ⟨(d, s), hds⟩, hxy⟩
  · intro y
    obtain ⟨⟨x, s⟩, hxy⟩ := hj.surj y
    obtain ⟨d, hds⟩ := hd s
    refine ⟨e.symm x, ⟨(d, s), hds⟩, ?_⟩
    change (s : R) • y = j (e (e.symm x))
    rw [e.apply_symm_apply]
    exact hxy
  · intro x x' hxx
    obtain ⟨s, he⟩ := hj.exists_of_eq hxx
    obtain ⟨d, hds⟩ := hd s
    exact ⟨⟨(d, s), hds⟩, e.injective ((hds.1 x).trans (he.trans (hds.1 x').symm))⟩

end CompareLocalizations

section Comparison

open GroupCompletionHomologySpec (CommutativeMonoidalSpace bar completion componentDenominators)
open StabilizationCompletionHomologySpec (HomologyLocalizationAt)
open P202Specs.AlexanderWhitney (productMap)
open scoped MonoidAlgebra ZeroObject

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private abbrev classScalar (T : E) : classDenominators E :=
  ⟨MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (isoClass T)), ⟨_, rfl⟩⟩

private theorem classScalar_surjective : Function.Surjective (classScalar (E := E)) := by
  intro s
  obtain ⟨a, ha⟩ := s.property
  obtain ⟨T, hT⟩ := Quotient.mk_surjective a.toAdd
  refine ⟨T, Subtype.ext ?_⟩
  have ht : a = Multiplicative.ofAdd (isoClass T) := hT.symm
  exact (congrArg (MonoidAlgebra.of ℤ _) ht).symm.trans ha

private theorem classScalar_smul (P : ModuleCat.{u} ℤ)
    (ρ : ClassMonoid E →* Module.End ℤ P) (T : E) (x : P) :
    letI := representationModule P ρ
    (classScalar T : ClassRing E) • x = ρ (Multiplicative.ofAdd (isoClass T)) x := by
  change (MonoidAlgebra.lift ℤ _ _ ρ) (MonoidAlgebra.of ℤ _ _) x = _
  rw [MonoidAlgebra.lift_of]

private theorem coeff_natural {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (n : ℕ) (x : H (classifyingModel C) n) :
    (classifyingCoefficientIso n).hom.app (Cat.of D) (Hmap (classifyingModelMap F) n x) =
      (classifyingHomology integralCoefficients n).map F.toCatHom
        ((classifyingCoefficientIso n).hom.app (Cat.of C) x) :=
  CategoryTheory.congr_fun ((classifyingCoefficientIso n).hom.naturality F.toCatHom) x

private theorem joined_of_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (x : X) : Joined (f x) (g x) := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.toContinuousMap.comp (ContinuousMap.id _ |>.prodMk (ContinuousMap.const _ x)),
    p.apply_zero x, p.apply_one x⟩⟩

open private edgeUnit from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.GroupCompletionHomology in
private theorem completion_comparison {X : ReducedSimplicialBar.{u}} {C D : Type u}
    [SmallCategory C] [SmallCategory D] [MonoidalCategory C] [MonoidalCategory D]
    (f : X.rows ⟶ (monoidalCategoryBar C).rows) (F : C ⥤ D) [F.Monoidal] :
    let k₁ : completedSpace X ⟶ completedSpace (monoidalCategoryBar C) :=
      TopCat.ofHom (completionMap (realizedRowsMap f)).map
    let k₂ : completedSpace (monoidalCategoryBar C) ⟶ completedSpace (monoidalCategoryBar D) :=
      TopCat.ofHom (completionMap (monoidalCategorySpaceMap F)).map
    (edgeUnit X ≫ k₁ ≫ k₂).hom.Homotopic
      (comparisonOnFirstRow f ≫ classifyingModelMap F ≫
        classifyingUnitMap D).hom := by
  intro k₁ k₂
  let e₀ := (realizedRowsMap f).app (op ⦋1⦌)
  have H : edgeUnit X ≫ k₁ = e₀ ≫ edgeUnit (monoidalCategoryBar C) := by
    ext x : 1
    letI : CompactlyGeneratedSpace (monoidSpace X) :=
      kification_cg (SSet.toTop.obj (X.rows.obj (op ⦋1⦌)))
    letI : CompactlyGeneratedSpace (monoidSpace (monoidalCategoryBar C)) :=
      kification_cg (SSet.toTop.obj ((monoidalCategoryBar C).rows.obj (op ⦋1⦌)))
    exact Topology.groupCompletionUnit_natural (realizedRowsMap f) x
  have H' := (completionAfterEvaluation C).comp (ContinuousMap.Homotopic.refl e₀.hom)
  rw [← Category.assoc, H]
  exact ((ContinuousMap.Homotopic.refl k₂.hom).comp H').trans
    ((Topology.ReducedBarRealizationComparison.monoidalClassifyingUnit_natural F).comp
      (ContinuousMap.Homotopic.refl (comparisonOnFirstRow f).hom))

set_option maxHeartbeats 800000 in
private theorem compareAtNat [M : MonoidalCategory (Core E)] [N : MonoidalCategory (Fractions E)]
    (hM : M.toMonoidalCategoryStruct = coreSumStruct) (hN : N.toMonoidalCategoryStruct = sumStruct)
    [(inclusion (E := E)).Monoidal] (S : CommutativeMonoidalSpace.{u})
    (f : (bar S).rows ⟶ (monoidalCategoryBar (Core E)).rows)
    (hrows : ∀ n, HasHomotopyInverse ((realizedRowsMap f).app n).hom)
    (hloops : HasHomotopyInverse (completionMap (realizedRowsMap f)).map)
    (hS : HomologyLocalizationAt S)
    (hD : HasHomotopyInverse (monoidalClassifyingUnit (Fractions E))) (n : ℕ) :
    IsIso (Hmap (TopCat.ofHom
      (completionMap (monoidalCategorySpaceMap (inclusion (E := E)))).map) n) := by
  let X := bar S
  let Y := monoidalCategoryBar (Core E)
  let Z := monoidalCategoryBar (Fractions E)
  let F := inclusion (E := E)
  let e := comparisonOnFirstRow f
  let v := classifyingModelMap F
  let d : classifyingModel (Fractions E) ⟶ completedSpace Z :=
    classifyingUnitMap (Fractions E)
  let k₁ : completedSpace X ⟶ completedSpace Y :=
    TopCat.ofHom (completionMap (realizedRowsMap f)).map
  let k₂ : completedSpace Y ⟶ completedSpace Z :=
    TopCat.ofHom (completionMap (monoidalCategorySpaceMap F)).map
  let k := k₁ ≫ k₂
  let g := completion S
  letI : (MonoidalString.evalOne (Core E)).IsEquivalence :=
    (show (MonoidalString.firstRowEquivalence (Core E)).functor.IsEquivalence from inferInstance)
  have he : HasHomotopyInverse e.hom := homotopyInverse_comp _ _
    (hrows (op ⦋1⦌)) (classifyingModelMap_homotopyInverse (MonoidalString.evalOne _))
  have h₂ : IsIso (Hmap ((realizedRowsMap f).app (op ⦋2⦌)) n) :=
    integralHomology_homotopyInverse (hrows (op ⦋2⦌)) n
  have hunit : (g ≫ k).hom.Homotopic (e ≫ v ≫ d).hom := completion_comparison f F
  obtain ⟨r, s, hr, hs, m, hm, hloc⟩ := hS
  letI := r
  letI := s
  obtain ⟨ρ, σ, hρ, hσ, j, hj, hjloc⟩ :=
    StabilizationHomology.homologyLocalization (E := E) integralCoefficients n
  letI := representationModule _ ρ
  letI := representationModule _ σ
  let P := CoreHomology (E := E) integralCoefficients n
  let Q := FractionHomology (E := E) integralCoefficients n
  let eP : H (classifyingModel (Core E)) n ≃ P :=
    ((classifyingCoefficientIso n).app (Cat.of (Core E))).toLinearEquiv.toEquiv
  let eQ : H (classifyingModel (Fractions E)) n ≃ Q :=
    ((classifyingCoefficientIso n).app (Cat.of (Fractions E))).toLinearEquiv.toEquiv
  haveI : IsIso (Hmap e n) := integralHomology_homotopyInverse he n
  haveI : IsIso (Hmap d n) := integralHomology_homotopyInverse hD n
  let eH : H (monoidSpace X) n ≃ P :=
    (Equiv.ofBijective (Hmap e n) (ConcreteCategory.bijective_of_isIso (Hmap e n))).trans eP
  let dH : H (classifyingModel (Fractions E)) n ≃ H (completedSpace Z) n :=
    Equiv.ofBijective (Hmap d n) (ConcreteCategory.bijective_of_isIso (Hmap d n))
  let q (b : H (completedSpace X) n) : Q := eQ (dH.symm (Hmap k n b))
  have eq_unit (a : H (monoidSpace X) n) : q (Hmap g n a) = j (eH a) := by
    have eq : Hmap k n (Hmap g n a) = dH (Hmap v n (Hmap e n a)) := by
      change _ = Hmap d n (Hmap v n (Hmap e n a))
      rw [← Hmap_comp g k, Hmap_homotopic hunit n, Hmap_comp e, Hmap_comp v]
    change eQ (dH.symm (Hmap k n (Hmap g n a))) = j (eP (Hmap e n a))
    rw [eq, dH.symm_apply_apply, hj]
    exact coeff_natural F n (Hmap e n a)
  let D := componentDenominators S
  let L := Set.range (fun x : monoidSpace X ↦ DirectSum.of (H (monoidSpace X)) 0 (pointClass _ x))
  have hhom (d₀ : D) : ∃ a : H (monoidSpace X) 0, (d₀ : ⨁ i, H (monoidSpace X) i) =
      DirectSum.of (H (monoidSpace X)) 0 a := componentDenominators_homogeneous S d₀
  have compat (x : monoidSpace X) (T : E) (hpath : Joined (e x) (modelVertex (⟨T⟩ : Core E))) :
      Compatible m n eH q (DirectSum.of (H (monoidSpace X)) 0 (pointClass _ x))
        (classScalar T : ClassRing E) := by
    constructor
    · intro a
      change eP (Hmap e n (leftAction _ n a)) = _
      rw [sourceTranslation f he hr n h₂ x ⟨T⟩ hpath, tensorLeft_core hM T]
      rw [classScalar_smul, hρ]
      exact coeff_natural (addCore T) n (Hmap e n a)
    · intro b
      rw [hm, PontryaginHomology.pointClass_naturality, loopPoint_mul X hs]
      rw [classScalar_smul, hσ]
      let τ := classifyingModelMap (secondTranslation T)
      let l := d (modelVertex (F.obj (⟨T⟩ : Core E)))
      have path : Joined (k (g x)) l := by
        refine (joined_of_homotopic hunit x).trans ?_
        have h := hpath.map (v ≫ d).hom.continuous
        change Joined (d (v (e x))) (d (classifyingModelMap F (modelVertex (⟨T⟩ : Core E)))) at h
        rw [classifyingModelMap_vertex] at h
        exact h
      have hτ : (τ ≫ d).hom.Homotopic (d ≫ loopTranslation Z l).hom :=
        ((ContinuousMap.Homotopic.refl d.hom).comp
          (Topology.ReducedBarRealizationComparison.classifyingModelHomotopy
            (fractionTranslationIso hN T).inv)).trans (classifyingUnit_translation (F.obj ⟨T⟩))
      have hk : loopTranslation X (g x) ≫ k = k ≫ loopTranslation Z (k (g x)) := by
        have h₁ : loopTranslation X (g x) ≫ k₁ = k₁ ≫ loopTranslation Y (k₁ (g x)) :=
          loopTranslation_natural f (g x)
        have h₂ : loopTranslation Y (k₁ (g x)) ≫ k₂ =
            k₂ ≫ loopTranslation Z (k₂ (k₁ (g x))) :=
          loopTranslation_natural (monoidalCategoryBarMap F) (k₁ (g x))
        dsimp only [k]
        rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
        rfl
      have htrans : Hmap k n (Hmap (loopTranslation X (g x)) n b) =
          Hmap (loopTranslation Z l) n (Hmap k n b) := by
        rw [← Hmap_comp, hk, Hmap_comp k, Hmap_homotopic (loopTranslation_homotopic path) n]
      have hdtrans : dH.symm (Hmap (loopTranslation Z l) n (Hmap k n b)) =
          Hmap τ n (dH.symm (Hmap k n b)) := by
        apply dH.injective
        rw [dH.apply_symm_apply]
        change _ = Hmap d n (Hmap τ n (dH.symm (Hmap k n b)))
        rw [← Hmap_comp τ d, Hmap_homotopic hτ n, Hmap_comp d]
        exact congrArg (Hmap (loopTranslation Z l) n) (dH.apply_symm_apply _).symm
      change eQ (dH.symm (Hmap k n (Hmap (loopTranslation X (g x)) n b))) =
        (classifyingHomology integralCoefficients n).map (secondTranslation T).toCatHom
          (eQ (dH.symm (Hmap k n b)))
      rw [htrans, hdtrans]
      exact coeff_natural (secondTranslation T) n _
  have allD : ∀ d₀ : D, ∃ t : classDenominators E, Compatible m n eH q d₀ (t : ClassRing E) := by
    intro d₀
    apply compatible_all m (fun i ↦ (Hmap g i).hom.toAddMonoidHom) hm L (classDenominators E)
        (fun d hd ↦ hhom ⟨d, hd⟩) n eH q _ d₀ d₀.property
    rintro _ ⟨x, rfl⟩
    obtain ⟨T, ht⟩ := joined_modelVertex (e x)
    exact ⟨classScalar T.of, compat x T.of ht.symm⟩
  have allS : ∀ t : classDenominators E, ∃ d₀ : D, Compatible m n eH q d₀ (t : ClassRing E) := by
    intro t
    obtain ⟨T, rfl⟩ := classScalar_surjective t
    obtain ⟨p, _, h⟩ := he
    let x := p (modelVertex (⟨T⟩ : Core E))
    have hx : Joined (e x) (modelVertex (⟨T⟩ : Core E)) :=
      joined_of_homotopic (f := TopCat.ofHom (e.hom.comp p)) (g := 𝟙 _) h _
    refine ⟨⟨DirectSum.of (H (monoidSpace X)) 0 (pointClass _ x),
      Submonoid.subset_closure ⟨x, rfl⟩⟩, compat x T hx⟩
  have hq := gradedComparison_bijective m (fun i ↦ (Hmap g i).hom.toAddMonoidHom) hm D hloc
    hhom (classDenominators E) j hjloc n eH q eq_unit allD allS
  have hkBij : Function.Bijective (Hmap k n) := by
    exact ((dH.symm.trans eQ).bijective.of_comp_iff' (Hmap k n)).mp hq
  haveI : IsIso (Hmap k₁ n) := integralHomology_homotopyInverse hloops n
  haveI : IsIso (Hmap k n) := (ConcreteCategory.isIso_iff_bijective _).mpr hkBij
  haveI : IsIso (Hmap k₁ n ≫ Hmap k₂ n) := by rw [← Functor.map_comp]; exact ‹IsIso (Hmap k n)›
  exact IsIso.of_isIso_comp_left (Hmap k₁ n) (Hmap k₂ n)

end Comparison

open private weakEquivalence_kRealization from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private realizedNerveEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

open GroupCompletionHomologySpec StabilizationGammaModelSpec in
/-- The comparison of the actual two localizations gives the integral homology
isomorphism for the loop of the bar of the canonical inclusion. -/
theorem inclusionLoopMap_homology_isIso_conditional
    (_coreGammaComparison : StabilizationGammaModelSpec.coreGammaComparison.{u}) :
    StabilizationCompletionHomologySpec.inclusionLoopMap_homology_isIso.{u} := by
  intro E _ _ _ M N hM hN
  letI := M
  letI := N
  intro F _ _
  letI := F.toMonoidal
  intro G S R hS _ hloc hd n
  by_cases hn : n < 0
  · let X := PontryaginHomologySpec.completedSpace (monoidalCategoryBar (Core E))
    let Y := PontryaginHomologySpec.completedSpace (monoidalCategoryBar (Fractions E))
    let f : X ⟶ Y := TopCat.ofHom
      (completionMap (monoidalCategorySpaceMap (inclusion (E := E)))).map
    change IsIso ((integralHomology n).map f)
    let h₁ := integralHomology_negative X n hn
    let h₂ := integralHomology_negative Y n hn
    let e := h₁.iso h₂
    have h : (integralHomology n).map f = e.hom := h₁.eq_of_src _ _
    rw [h]
    infer_instance
  · lift n to ℕ using (Int.le_of_not_gt hn)
    cases S with
    | mk diag hzero hspecial =>
      change diag = G.diagram at hS
      subst diag
      let S : CommutativeMonoidalSpace.{u} := ⟨G.diagram, hzero, hspecial⟩
      let f : (bar S).rows ⟶ (monoidalCategoryBar (Core E)).rows := R.nerveRows
      have hrows (i : SimplexCategoryᵒᵖ) : HasHomotopyInverse ((realizedRowsMap f).app i).hom := by
        letI := R.equivalence i
        exact classifyingModelMap_homotopyInverse (R.rows.app i).toFunctor
      have hweak (i : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((realizedRowsMap f).app i).hom := by
        letI := R.equivalence i
        exact weakEquivalence_kRealization (realizedNerveEquivalence (R.rows.app i).toFunctor)
      have hloops := (Topology.ReducedBarRealizationComparison.completionMap_of_rowEquivalences f hweak).2
      exact compareAtNat hM hN S f hrows hloops hloc hd n

end KTheoryFoundations.Exact.StabilizationCompletionHomology

universe v8_closure_b149a41fbf7888ed_u0
theorem _root_.«KTheoryFoundations».«Exact».«StabilizationCompletionHomology».«inclusionLoopMap_homology_isIso» : _root_.«KTheoryFoundations».«StabilizationCompletionHomologySpec».«inclusionLoopMap_homology_isIso».{v8_closure_b149a41fbf7888ed_u0} :=
  @_root_.«KTheoryFoundations».«Exact».«StabilizationCompletionHomology».«inclusionLoopMap_homology_isIso_conditional».{v8_closure_b149a41fbf7888ed_u0} (@_root_.«KTheoryFoundations».«Exact».«StabilizationGammaModel».«coreGammaComparison».{v8_closure_b149a41fbf7888ed_u0})
