import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseFiberTest

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseFiberTest
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.MappingCore GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.MotYonedaFree

variable {X Y B T : SSet.{u}}

private lemma vertexProperty {P : Vertex Y → Prop} (x : Vertex (fullPart Y P : SSet)) :
    P x.val := by
  simpa using x.property (𝟙 _)

private def liftVertices {A J : SSet.{u}} {P : Vertex A → Prop} (f : J ⟶ A) (h : ∀ x : Vertex J, P (f.app _ x)) :
    J ⟶ (fullPart A P : SSet) :=
  Subcomplex.lift f (by
    intro n z hz
    obtain ⟨w,rfl⟩ := hz
    intro i
    rw [← NatTrans.naturality_apply]
    exact h _)

lemma fullKan [Y.KanComplex] (P : Vertex Y → Prop) :
    (fullPart Y P).toSSet.KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro D E j hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a _} _ => ?_⟩
  cases n with
  | zero =>
    refine ⟨⟨SSet.const (MotKan.hornPoint i) ≫ a, ?_, by subsingleton⟩⟩
    rw [← Category.assoc, comp_const]
    have e : SSet.const (X := (Λ[1,i] : SSet.{u})) (MotKan.hornPoint i) = 𝟙 _ := by
      ext m z
      apply Subtype.ext
      exact (MotKan.horn_val i _).trans (MotKan.horn_val i z).symm
    rw [e, Category.id_comp]
  | succ n =>
    obtain ⟨d, hd⟩ := KanComplex.hornFilling (a ≫ (fullPart _ P).ι)
    have h (z : Vertex Δ[n+2]) : P (d.app _ z) := by
      let w : Vertex (Λ[n+2,i] : SSet) := ⟨z, by rw [horn_obj_zero]; trivial⟩
      have e : (a.app _ w).val = d.app _ z := by
        have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋0⦌)) w
        exact eq
      rw [← e]
      exact vertexProperty _
    refine ⟨⟨liftVertices d h, ?_, by subsingleton⟩⟩
    apply (cancel_mono (fullPart _ P).ι).mp
    rw [Category.assoc]
    exact hd.symm

abbrev proj (f : X ⟶ Y) (g : B ⟶ Y) : pathPullback f g ⟶ B :=
  first _ _ ≫ snd X B

lemma spanExt {f : X ⟶ Y} {g : B ⟶ Y} {a b : T ⟶ pathPullback f g}
    (h : a ≫ first _ _ ≫ fst X B = b ≫ first _ _ ≫ fst X B)
    (k : a ≫ proj f g = b ≫ proj f g)
    (e : a ≫ second _ _ = b ≫ second _ _) : a = b :=
  over_ext (CartesianMonoidalCategory.hom_ext _ _ h k) e

lemma projFibration [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (g : B ⟶ Y) :
    Fibration (proj f g) := by
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro D E j hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro a b sq
  have hi := anodyneExtensions.horn_ι.{u} i
  obtain ⟨x,hx⟩ := extendKan _ hi (a ≫ first _ _ ≫ fst _ B)
  obtain ⟨q,hq,h,k⟩ := pathExtension _ hi (x ≫ f) (b ≫ g) (a ≫ second _ _)
    (by rw [← Category.assoc,hx]; exact (condition a).1)
    (by rw [← Category.assoc,← sq.w]; exact (condition a).2)
  exact ⟨⟨pairOver (CartesianMonoidalCategory.lift x b) q (end_condition.mpr ⟨h,k⟩),
    spanExt hx sq.w.symm hq, rfl⟩⟩

/-- Over a fixed vertex of B, the second coordinate is forced. The remaining
data are precisely a point of X and a path to the given image in Y. -/
lemma projBoundary [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (g : B ⟶ Y)
    (h : ∀ b : Vertex B, Contractible (paths f (SSet.const (g.app _ b)))) :
    Kan.BoundaryTest (proj f g) := by
  have := projFibration f g
  apply (MotKan.fibers (proj f g)).2.mpr
  apply (MotKan.fiberTest _).mpr
  intro b n a e
  let y := g.app _ b
  let s : (∂Δ[n] : SSet) ⟶ paths f (SSet.const y) :=
    pairOver (a ≫ first _ _ ≫ fst X B) (a ≫ second _ _)
      (end_condition.mpr ⟨(condition a).1, by
        rw [comp_const]
        change _ = SSet.const (g.app _ b)
        rw [← SSet.const_comp b g, ← e]
        exact (condition a).2⟩)
  obtain ⟨d,hd⟩ := h b n s
  let x := d ≫ first _ _
  let z := d ≫ second _ _
  let l : Δ[n] ⟶ pathPullback f g :=
    pairOver (CartesianMonoidalCategory.lift x (SSet.const b)) z
      (end_condition.mpr ⟨(condition d).1, by
        change _ = SSet.const b ≫ g
        rw [SSet.const_comp]
        exact (condition d).2.trans (comp_const _ _)⟩)
  refine ⟨l, ?_, rfl⟩
  apply spanExt
  · exact congrArg (fun t : (∂Δ[n] : SSet) ⟶ paths f (SSet.const y) => t ≫ first _ _) hd
  · rw [Category.assoc, e]
    exact comp_const _ _
  · exact congrArg (fun t : (∂Δ[n] : SSet) ⟶ paths f (SSet.const y) => t ≫ second _ _) hd

/-- Extend a square with a prescribed homotopy in the ambient space. -/
lemma extendSquare [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (g : B ⟶ Y)
    (h : ∀ b : Vertex B, Contractible (paths f (SSet.const (g.app _ b))))
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ B)
    (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = a ≫ f) (h₁ : ι₁ ≫ H = ∂Δ[n].ι ≫ b ≫ g) :
    ∃ (d : Δ[n] ⟶ X) (K : Δ[n] ⊗ Δ[1] ⟶ Y),
      ∂Δ[n].ι ≫ d = a ∧ ι₀ ≫ K = d ≫ f ∧ ι₁ ≫ K = b ≫ g ∧
      (∂Δ[n].ι ▷ Δ[1]) ≫ K = H := by
  let s : (∂Δ[n] : SSet) ⟶ pathPullback f g :=
    makePath (CartesianMonoidalCategory.lift a (∂Δ[n].ι ≫ b)) ((β_ _ _).hom ≫ H) ⟨h₀,h₁⟩
  have := projBoundary f g h n
  let sq : CommSq s ∂Δ[n].ι (proj f g) b := ⟨rfl⟩
  let z := sq.lift ≫ second _ _
  refine ⟨sq.lift ≫ first _ _ ≫ fst X B, (β_ _ _).hom ≫ uncurry z,
    ?_, (condition sq.lift).1, ?_, ?_⟩
  · erw [← Category.assoc, sq.fac_left]
    rfl
  · rw [← sq.fac_right]
    exact (condition sq.lift).2
  · have e : ∂Δ[n].ι ≫ z = curry ((β_ _ _).hom ≫ H) := by
      unfold z
      erw [← Category.assoc, sq.fac_left]
      rfl
    have k := congrArg uncurry e
    rw [uncurry_natural_left,uncurry_curry] at k
    exact congrArg ((β_ _ _).hom ≫ ·) k

lemma fullHomotopy (P : Vertex Y → Prop) (a b : T ⟶ (fullPart Y P).toSSet)
    (K : T ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ K = a ≫ (fullPart Y P).ι) (h₁ : ι₁ ≫ K = b ≫ (fullPart Y P).ι) :
    ∃ L : T ⊗ Δ[1] ⟶ (fullPart Y P).toSSet, L ≫ (fullPart Y P).ι = K := by
  suffices h : ∀ z : Vertex (T ⊗ Δ[1]), P (K.app _ z) from ⟨liftVertices K h,rfl⟩
  intro z
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv z.2) with e|e
  · have w : ι₀.app _ z.1 = z := Prod.ext rfl (stdSimplex.obj₀Equiv.injective e.symm)
    have q : K.app _ (ι₀.app _ z.1) = (a.app _ z.1).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) z.1
    rw [← w, q]
    exact vertexProperty _
  · have w : ι₁.app _ z.1 = z := Prod.ext rfl (stdSimplex.obj₀Equiv.injective e.symm)
    have q : K.app _ (ι₁.app _ z.1) = (b.app _ z.1).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z.1
    rw [← w, q]
    exact vertexProperty _

theorem fiberTest : Expected.fiberTest.{u} := by
  intro X Y _ _ P p h
  have := fullKan P
  apply (MotKan.homotopyTest p).mp
  intro n a b H h₀ h₁
  let j := (fullPart Y P).ι
  obtain ⟨d,K,hd,k₀,k₁,e⟩ := extendSquare (p ≫ j) j (fun y => h _ (vertexProperty y))
    n a b (H ≫ j) (by rw [← Category.assoc,h₀,Category.assoc])
    (by rw [← Category.assoc,h₁,Category.assoc])
  obtain ⟨L,r⟩ := fullHomotopy P (d ≫ p) b K (by rw [Category.assoc]; exact k₀) k₁
  refine ⟨d,L,hd,?_,?_,?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc,Category.assoc]
    exact (congrArg (ι₀ ≫ ·) r).trans k₀
  · apply (cancel_mono j).mp
    rw [Category.assoc]
    exact (congrArg (ι₁ ≫ ·) r).trans k₁
  · apply (cancel_mono j).mp
    rw [Category.assoc]
    exact (congrArg ((∂Δ[n].ι ▷ Δ[1]) ≫ ·) r).trans e

end GeoVolumeTwo.MotInverseFiberTest
