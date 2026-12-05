import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductTangentSpaces
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
/-! The projection identification and the derivative of a smooth pair. -/
namespace Geo06.ProductTangentSpaces

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.ProductTangentSpaces
open Specs.Geo06.TangentDifferential
open Filter Set

universe u

private theorem smoothConstant {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (q : N) :
    IsSmoothMap S T (fun _ => q) := by
  intro p
  refine ⟨continuousAt_const, ?_⟩
  intro e he d hd hp hq
  exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d q).val,
    contDiffOn_const, Eventually.of_forall (fun _ => rfl)⟩

private theorem differentialConstant
    (germFormula : differential_germ_formulaType.{u})
    {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (q : N) (p : M)
    (hf : IsSmoothMap S T (fun _ => q)) :
    differentialValue S T (fun _ => q) hf p = 0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  obtain ⟨r, hr⟩ : ∃ r : N → ℝ, Germ.ofFun r = h.val :=
    Germ.inductionOn h.val (fun r => ⟨r, rfl⟩)
  obtain ⟨k, hk, heval⟩ := germFormula S T (fun _ => q) hf p h r hr
  have hconst : k = algebraMap ℝ (SmoothGerm S p) (r q) := Subtype.ext hk.symm
  change (differentialValue S T (fun _ => q) hf p v).val h = 0
  rw [heval v, hconst]
  exact SmoothManifolds.derivation_kills_constants (germEvaluation S p) v (r q)

private theorem differentialComp
    (chainRule : differential_comp_eqType.{u})
    {n m l : ℕ} {a b c : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (U : SmoothManifold l c Q)
    (f : M → N) (g : N → Q) (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (hgf : IsSmoothMap S U (g ∘ f)) (p : M) :
    (differentialValue T U g hg (f p)).comp (differentialValue S T f hf p) =
      differentialValue S U (g ∘ f) hgf p := by
  obtain ⟨_, hcomp⟩ := chainRule S T U f g hf hg p
  exact hcomp.symm

private theorem projectionDifferential_surjective
    (chainRule : differential_comp_eqType.{u})
    (identityRule : differential_id_eqType.{u})
    (germFormula : differential_germ_formulaType.{u})
    {n m l : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (P : SmoothManifold l k (M × N)) (hMap : ProductMapProperty.{u,u,u} S T P) (p : M × N) :
    Function.Surjective
      ((differentialValue P S Prod.fst hMap.1 p).prod
        (differentialValue P T Prod.snd hMap.2.1 p)) := by
  obtain ⟨hiS, hIdS⟩ := identityRule S p.1
  obtain ⟨hiT, hIdT⟩ := identityRule T p.2
  let i : M → M × N := fun x => (x, p.2)
  let j : N → M × N := fun y => (p.1, y)
  have hcS : IsSmoothMap T S (fun _ => p.1) := smoothConstant T S p.1
  have hcT : IsSmoothMap S T (fun _ => p.2) := smoothConstant S T p.2
  have hi : IsSmoothMap S P i := (hMap.2.2 S i).mpr ⟨hiS, hcT⟩
  have hj : IsSmoothMap T P j := (hMap.2.2 T j).mpr ⟨hcS, hiT⟩
  let di : TangentSpace S p.1 →ₗ[ℝ] TangentSpace P p := differentialValue S P i hi p.1
  let dj : TangentSpace T p.2 →ₗ[ℝ] TangentSpace P p := differentialValue T P j hj p.2
  let dfst := differentialValue P S Prod.fst hMap.1 p
  let dsnd := differentialValue P T Prod.snd hMap.2.1 p
  have hfi : dfst.comp di = LinearMap.id :=
    (differentialComp chainRule S P S i Prod.fst hi hMap.1 hiS p.1).trans hIdS
  have hfj : dfst.comp dj = 0 :=
    (differentialComp chainRule T P S j Prod.fst hj hMap.1 hcS p.2).trans
      (differentialConstant germFormula T S p.1 p.2 hcS)
  have hsi : dsnd.comp di = 0 :=
    (differentialComp chainRule S P T i Prod.snd hi hMap.2.1 hcT p.1).trans
      (differentialConstant germFormula S T p.2 p.1 hcT)
  have hsj : dsnd.comp dj = LinearMap.id :=
    (differentialComp chainRule T P T j Prod.snd hj hMap.2.1 hiT p.2).trans hIdT
  intro w
  refine ⟨di w.1 + dj w.2, Prod.ext ?_ ?_⟩
  · change dfst (di w.1 + dj w.2) = w.1
    rw [map_add]
    change (dfst.comp di) w.1 + (dfst.comp dj) w.2 = w.1
    rw [hfi, hfj]
    simp
  · change dsnd (di w.1 + dj w.2) = w.2
    rw [map_add]
    change (dsnd.comp di) w.1 + (dsnd.comp dj) w.2 = w.2
    rw [hsi, hsj]
    simp

theorem differential_product_conditional
    (chainRule : differential_comp_eqType.{u})
    (identityRule : differential_id_eqType.{u})
    (germFormula : differential_germ_formulaType.{u}) :
    differential_productType.{u} := by
  intro n m a b k M N _ _ S T P hP p
  let L := (differentialValue P S Prod.fst hP.1.1 p).prod
    (differentialValue P T Prod.snd hP.1.2.1 p)
  have hsurj : Function.Surjective L :=
    projectionDifferential_surjective chainRule identityRule germFormula S T P hP.1 p
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p.1
  obtain ⟨d, hd, hpd⟩ := T.smoothStructure.property.1.1 p.2
  obtain ⟨_, basisS, _, _⟩ := SmoothManifolds.coordinate_tangent_model S p.1 e he hpe
  obtain ⟨_, basisT, _, _⟩ := SmoothManifolds.coordinate_tangent_model T p.2 d hd hpd
  have ⟨finiteP, dimP⟩ := SmoothManifolds.tangent_dimension P p
  let basis := basisS.prod basisT
  let : FiniteDimensional ℝ (TangentSpace P p) := finiteP
  let : FiniteDimensional ℝ (TangentSpace S p.1 × TangentSpace T p.2) :=
    Module.Finite.of_basis basis
  have hdim : Module.finrank ℝ (TangentSpace P p) =
      Module.finrank ℝ (TangentSpace S p.1 × TangentSpace T p.2) := by
    rw [dimP, Module.finrank_eq_card_basis basis, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := TangentSpace P p) (V₂ := TangentSpace S p.1 × TangentSpace T p.2)
      hdim (f := L)).mpr hsurj
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, rfl⟩

theorem differential_pair_conditional (chainRule : differential_comp_eqType.{u}) :
    differential_pairType.{u} := by
  intro n m l a b c k M N Q _ _ _ S T U P hP f g hf hg
  let pair : Q → M × N := fun x => (f x, g x)
  have hpair : IsSmoothMap U P pair := (hP.1.2.2 U pair).mpr ⟨hf, hg⟩
  refine ⟨hpair, fun p => ?_⟩
  have hfst := differentialComp chainRule U P S pair Prod.fst hpair hP.1.1 hf p
  have hsnd := differentialComp chainRule U P T pair Prod.snd hpair hP.1.2.1 hg p
  apply LinearMap.ext
  intro v
  exact Prod.ext (LinearMap.congr_fun hfst v) (LinearMap.congr_fun hsnd v)

end Geo06.ProductTangentSpaces

universe v8_closure_d79b1fc72aa81aba_u0
theorem _root_.«Geo06».«ProductTangentSpaces».«differential_pair» : _root_.«Specs».«Geo06».«ProductTangentSpaces».«differential_pairType».{v8_closure_d79b1fc72aa81aba_u0} :=
  @_root_.«Geo06».«ProductTangentSpaces».«differential_pair_conditional».{v8_closure_d79b1fc72aa81aba_u0} (@_root_.«Geo06».«TangentDifferential».«differential_comp_eq».{v8_closure_d79b1fc72aa81aba_u0})
theorem _root_.«Geo06».«ProductTangentSpaces».«differential_product» : _root_.«Specs».«Geo06».«ProductTangentSpaces».«differential_productType».{v8_closure_d79b1fc72aa81aba_u0} :=
  @_root_.«Geo06».«ProductTangentSpaces».«differential_product_conditional».{v8_closure_d79b1fc72aa81aba_u0} (@_root_.«Geo06».«TangentDifferential».«differential_comp_eq».{v8_closure_d79b1fc72aa81aba_u0}) (@_root_.«Geo06».«TangentDifferential».«differential_id_eq».{v8_closure_d79b1fc72aa81aba_u0}) (@_root_.«Geo06».«TangentDifferential».«differential_germ_formula».{v8_closure_d79b1fc72aa81aba_u0})
