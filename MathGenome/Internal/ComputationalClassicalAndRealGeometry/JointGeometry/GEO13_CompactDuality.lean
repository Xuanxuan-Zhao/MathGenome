import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.AbsoluteProductAlgebra
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeHomologyKunneth
import Mathlib.Algebra.Field.ZMod

noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum

namespace JointGeometry.CompactDuality

open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ IsAbsoluteClass)
open JointGeometry.Fundamental (closedClass closedClass_spec)
open JointGeometry.Homology (chains H homologyCross)
open P202Specs.LocalOrientation (Manifold Orientation forgetSmooth localPair IsGenerator)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.CompactOrientation (absoluteToSupported)
open P202Specs.PoincareDuality (forgetSupport)
open P202Specs.RelativeSingularChains (PairMap projection projection_map relativeMap relativeHomologyFunctor)
open P202Specs.AlexanderWhitney (Diagonal)
open Top03Specs.HomologyCrossProduct (unionPair absoluteToRelative homologyCrossProduct)
open Top03Specs.RelativeHomologyKunneth (OpenPair)

universe u

theorem capDuality : Specs.capDuality_type.{u} := by
  intro n a M _ S hS
  let : CompactSpace M := hS.1
  obtain ⟨E, _⟩ := JointGeometry.Smooth.closedEuclidean S hS
  let A := forgetSmooth E
  obtain ⟨_, o, ho, _⟩ := P202.LocalOrientation.modTwoOrientation n M A
  let orient : Orientation F₂ A := ⟨o, ho⟩
  let D := P202.CompactSupport.dualityData.{0,u} F₂
  obtain ⟨hf, μ, hμ, hcap⟩ :=
    P202.PoincareDuality.compactIdentification F₂ D n M A orient isCompact_univ
  have hFund : μ = closedClass S hS := by
    apply (closedClass_spec S hS).2
    intro x
    change IsGenerator F₂
      (P202Specs.LocalOrientation.restrictPoint F₂ (Set.mem_univ x) n
        (absoluteToSupported F₂ M n μ))
    rw [hμ x (Set.mem_univ x)]
    exact ho.1 x
  have hD := P202.PoincareDuality.duality F₂ D n M A orient
  let e (p : ℤ) := (LinearEquiv.ofBijective (forgetSupport F₂ M p) (hf p)).symm.trans
    (LinearEquiv.ofBijective (D.D n M A orient p) (hD p))
  refine ⟨e, ?_⟩
  intro p a z hz
  exact hcap p a z (hz.trans hFund.symm)

theorem exteriorEvaluation : Specs.exteriorEvaluation_type.{u} := by
  intro X Y p q a b z t
  exact P202.DeRhamRing.externalCup_evaluation F₂ p q
    (P202.EilenbergZilber.externalProductData F₂)
    ((Top03Specs.AbsoluteProductAlgebra.cupRing F₂).ring
      (P202Specs.AlexanderWhitney.productSpace X Y)) a b z t

private theorem relativeProduct_injective (P Q : OpenPair.{u}) (p q : ℕ) :
    Function.Injective (homologyCrossProduct F₂ P.val Q.val p q) := by
  obtain ⟨_, _, ⟨s⟩, _⟩ := Top03.Products.relativeHomologyKunneth.{0,u} F₂
  let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
  rw [← s.α_product P Q p q]
  classical
  apply (s.injective_α P Q (p + q)).comp
  intro a b hab
  let B (j : Diagonal (p + q)) :=
    Top03Specs.RelativeHomologyKunneth.TensorSummand F₂ P.val Q.val j.val
  change DirectSum.lof F₂ _ B i a = DirectSum.lof F₂ _ B i b at hab
  exact (DirectSum.component.lof_self F₂ (M := B) i a).symm.trans
    ((congrArg (DirectSum.component F₂ _ B i) hab).trans
      (DirectSum.component.lof_self F₂ (M := B) i b))

private theorem tensorGenerators_ne_zero {V W : Type*} [AddCommGroup V] [Module F₂ V]
    [AddCommGroup W] [Module F₂ W] {a : V} {b : W}
    (ha : IsGenerator F₂ a) (hb : IsGenerator F₂ b) : a ⊗ₜ[F₂] b ≠ 0 := by
  let e := P202.LocalOrientation.generatorEquiv F₂ a ha
  let f := P202.LocalOrientation.generatorEquiv F₂ b hb
  have he : e 1 = a := by
    rw [P202.LocalOrientation.generatorEquiv_apply, one_smul]
  have hf : f 1 = b := by
    rw [P202.LocalOrientation.generatorEquiv_apply, one_smul]
  intro h
  have hh := congrArg
    (fun z => TensorProduct.lid F₂ F₂ (TensorProduct.map e.symm.toLinearMap f.symm.toLinearMap z))
    h
  rw [TensorProduct.map_tmul, ← he, ← hf] at hh
  exact one_ne_zero (by
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul,
      one_smul, map_zero] using hh)

private def localProductIso {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (x : M) (y : N) : unionPair (localPair M x) (localPair N y) ≅ localPair (M × N) (x, y) where
  hom := ⟨𝟙 _, by
    intro z hz
    change z.1 ≠ x ∨ z.2 ≠ y at hz
    change z ≠ (x, y)
    rintro rfl
    exact hz.elim (fun h => h rfl) (fun h => h rfl)⟩
  inv := ⟨𝟙 _, by
    classical
    intro z hz
    change z ≠ (x, y) at hz
    change z.1 ≠ x ∨ z.2 ≠ y
    exact not_and_or.mp (fun h => hz (Prod.ext h.1 h.2))⟩
  hom_inv_id := PairMap.ext _ _ (Category.id_comp _)
  inv_hom_id := PairMap.ext _ _ (Category.id_comp _)

/-- Localization of the ordinary shuffle product is the relative shuffle
product for the two punctured pairs. -/
private theorem absoluteLocalValues_product {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] (x : M) (y : N) (n m : ℕ)
    (g : H F₂ (TopCat.of M) (n : ℤ)) (h : H F₂ (TopCat.of N) (m : ℤ)) :
    absoluteLocalValues F₂ (n + m)
      (homologyCross F₂ (TopCat.of M) (TopCat.of N) n m (g ⊗ₜ[F₂] h)) (x, y) =
    (relativeHomologyFunctor F₂ F₂ ((n + m : ℕ) : ℤ)).map (localProductIso x y).hom
      (homologyCrossProduct F₂ (localPair M x) (localPair N y) n m
        (absoluteLocalValues F₂ n g x ⊗ₜ[F₂] absoluteLocalValues F₂ m h y)) := by
  let P := localPair M x
  let Q := localPair N y
  let K := chains.{0,u} F₂
  let i : ℤ := (n + m : ℕ)
  let f := (localProductIso x y).hom
  have hproj := projection_map K f
  change projection K (unionPair P Q) ≫ relativeMap K f =
      K.map (𝟙 (TopCat.of (M × N))) ≫ projection K (localPair (M × N) (x, y)) at hproj
  rw [K.map_id] at hproj
  have quotient_square := congrArg (fun k => homologyMap k i)
    (hproj.trans (Category.id_comp (projection K (localPair (M × N) (x, y)))))
  rw [homologyMap_comp] at quotient_square
  let v := homologyCross F₂ (TopCat.of M) (TopCat.of N) n m (g ⊗ₜ[F₂] h)
  have product_projection := congrArg (fun k => k v) quotient_square.symm
  have relative_cross := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_absolute F₂ P Q n m) (g ⊗ₜ[F₂] h)
  change absoluteToRelative F₂ (unionPair P Q) (n + m) v =
    homologyCrossProduct F₂ P Q n m (TensorProduct.map
      (absoluteToRelative F₂ P n).hom (absoluteToRelative F₂ Q m).hom (g ⊗ₜ[F₂] h)) at relative_cross
  have on_tensors := relative_cross.trans (congrArg (homologyCrossProduct F₂ P Q n m)
    (TensorProduct.map_tmul (absoluteToRelative F₂ P n).hom
      (absoluteToRelative F₂ Q m).hom g h))
  have hg := P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection
    F₂ n g x
  have ht := P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection
    F₂ m h y
  have hp := P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection
    F₂ (n + m) v (x, y)
  have on_local_values := on_tensors.trans (congrArg (homologyCrossProduct F₂ P Q n m)
    (congrArg₂ (TensorProduct.tmul F₂) hg.symm ht.symm))
  exact hp.trans (product_projection.trans
    (congrArg (fun z => (relativeHomologyFunctor F₂ F₂ i).map f z) on_local_values))

theorem fundamentalClassProduct : Specs.fundamentalClassProduct_type.{u} := by
  intro n m a b c M N _ _ S T P hS hT hP
  apply (closedClass_spec P hP).2
  intro xy
  rcases xy with ⟨x, y⟩
  let : T2Space M := S.topologicalManifold.hausdorff
  let : T2Space N := T.topologicalManifold.hausdorff
  let U : OpenPair.{u} := ⟨localPair M x, isOpen_compl_singleton (x := x)⟩
  let V : OpenPair.{u} := ⟨localPair N y, isOpen_compl_singleton (x := y)⟩
  let g := absoluteLocalValues F₂ n (closedClass S hS) x
  let h := absoluteLocalValues F₂ m (closedClass T hT) y
  let k := homologyCrossProduct F₂ U.val V.val n m (g ⊗ₜ[F₂] h)
  have hk : k ≠ 0 := by
    intro hk
    apply tensorGenerators_ne_zero ((closedClass_spec S hS).1 x) ((closedClass_spec T hT).1 y)
    exact relativeProduct_injective U V n m (hk.trans (map_zero _).symm)
  obtain ⟨E, _⟩ := JointGeometry.Smooth.closedEuclidean P hP
  obtain ⟨e⟩ := (P202.LocalOrientation.localHomology F₂ (n + m) (M × N)
    (forgetSmooth E) (x, y) (n + m)).1 rfl
  let F := relativeHomologyFunctor F₂ F₂ ((n + m : ℕ) : ℤ)
  let L := (F.mapIso (localProductIso x y)).toLinearEquiv.trans e
  change IsGenerator F₂ (absoluteLocalValues F₂ (n + m)
    (homologyCross F₂ (TopCat.of M) (TopCat.of N) n m
      (closedClass S hS ⊗ₜ[F₂] closedClass T hT)) (x, y))
  rw [absoluteLocalValues_product]
  apply (P202.LocalOrientation.generator_map_iff F₂ e _).1
  apply (P202.LocalOrientation.generator_iff_isUnit F₂ _).2
  exact isUnit_iff_ne_zero.mpr (fun hz => hk (L.injective (hz.trans (map_zero L).symm)))

end JointGeometry.CompactDuality
