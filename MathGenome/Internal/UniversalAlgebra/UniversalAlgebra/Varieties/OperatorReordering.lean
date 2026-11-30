import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import Mathlib.Logic.Equiv.Basic

universe s u v w

namespace UniversalAlgebra

private def productMap {sig : Signature.{s}} {I : Type w} {B : I → Type u}
    {D : I → Type v} {M : ∀ i, Algebra sig (B i)} {N : ∀ i, Algebra sig (D i)}
    (f : ∀ i, Hom (M i) (N i)) : Hom (Algebra.pi M) (Algebra.pi N) :=
  Hom.piLift fun i => (f i).comp (Hom.piProj M i)

end UniversalAlgebra

namespace UniversalAlgebra.AlgClass

variable {sig : Signature.{s}} {K L : AlgClass.{s, u} sig}

theorem le_H (K : AlgClass.{s, u} sig) : K ⊆ H K := by
  intro A hA
  exact ⟨A, hA, Hom.id A.val.algebra, Function.surjective_id⟩

theorem le_S (K : AlgClass.{s, u} sig) : K ⊆ S K := by
  intro A hA
  exact ⟨A, hA, ⟨⟨Hom.id A.val.algebra, Function.injective_id⟩⟩⟩

theorem le_P (K : AlgClass.{s, u} sig) : K ⊆ P K := by
  intro A hA
  refine ⟨PUnit, fun _ => A, fun _ => hA, ⟨?_⟩⟩
  exact ⟨Equiv.piUnique (fun _ : PUnit => A.val.Carrier), fun _ _ => rfl⟩

theorem H_mono (h : K ⊆ L) : H K ⊆ H L := by
  rintro A ⟨B, hB, f, hf⟩
  exact ⟨B, h hB, f, hf⟩

theorem S_mono (h : K ⊆ L) : S K ⊆ S L := by
  rintro A ⟨B, hB, e⟩
  exact ⟨B, h hB, e⟩

theorem P_mono (h : K ⊆ L) : P K ⊆ P L := by
  rintro A ⟨J, B, hB, e⟩
  exact ⟨J, B, fun j => h (hB j), e⟩

theorem H_idempotent (K : AlgClass.{s, u} sig) : H (H K) = H K := by
  apply Set.Subset.antisymm _ (le_H (H K))
  rintro A ⟨B, ⟨C, hC, f, hf⟩, g, hg⟩
  exact ⟨C, hC, g.comp f, hg.comp hf⟩

theorem S_idempotent (K : AlgClass.{s, u} sig) : S (S K) = S K := by
  apply Set.Subset.antisymm _ (le_S (S K))
  rintro A ⟨B, ⟨C, hC, ⟨f⟩⟩, ⟨g⟩⟩
  exact ⟨C, hC, ⟨⟨f.val.comp g.val, f.property.comp g.property⟩⟩⟩

theorem P_idempotent (K : AlgClass.{s, u} sig) : P (P K) = P K := by
  apply Set.Subset.antisymm _ (le_P (P K))
  rintro A ⟨I, D, hD, ⟨outer⟩⟩
  -- Choose an inner presentation at each index of the outer product.
  choose J B hB hIso using hD
  let C (p : Σ i, J i) := B p.1 p.2
  let inner (i : I) := Classical.choice (hIso i)
  let flatten : AlgIso (NonemptyAlg.pi C).val.algebra (NonemptyAlg.pi D).val.algebra :=
    { toEquiv := (Equiv.piCurry (fun i j => (B i j).val.Carrier)).trans
        (Equiv.piCongrRight fun i => (inner i).toEquiv)
      map_op' := fun σ a => funext fun i =>
        (inner i).map_op' σ (fun k j => a k ⟨i, j⟩) }
  exact ⟨Σ i, J i, C, fun p => hB p.1 p.2,
    ⟨⟨flatten.toEquiv.trans outer.toEquiv, (outer.toHom.comp flatten.toHom).map_op'⟩⟩⟩

theorem SH_subset_HS (K : AlgClass.{s, u} sig) : S (H K) ⊆ H (S K) := by
  rintro A ⟨B, ⟨C, hC, f, hf⟩, ⟨e⟩⟩
  let : Nonempty A.val.Carrier := A.property
  -- Pull back the range of the embedding so that the surjection can be restricted.
  let V := e.val.rangeSubalgebra
  let U := f.preimageSubalgebra hf V
  let q : Hom U.toNonemptyAlg.val.algebra V.toNonemptyAlg.val.algebra :=
    ⟨fun x => ⟨f x.val, x.property⟩, fun σ a => Subtype.ext (f.map_op σ _)⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxU : f x ∈ V.val.val := by
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  have he : Function.Bijective e.val.toRange :=
    ⟨fun _ _ h => e.property (congrArg Subtype.val h), e.val.toRange_surjective⟩
  let r := e.val.toRange.inverse he
  exact ⟨U.toNonemptyAlg, ⟨C, hC, ⟨⟨IsSubuniverse.inclusion U.val.property,
    Subtype.val_injective⟩⟩⟩, r.comp q, (e.val.toRange.inverse_laws he).1.surjective.comp hq⟩

theorem PS_subset_SP (K : AlgClass.{s, u} sig) : P (S K) ⊆ S (P K) := by
  rintro A ⟨I, D, hD, ⟨iso⟩⟩
  choose B hB hEmb using hD
  let e (i : I) := Classical.choice (hEmb i)
  let f := productMap (fun i => (e i).val)
  have hf : Function.Injective f := Function.Injective.piMap (fun i => (e i).property)
  exact ⟨NonemptyAlg.pi B, ⟨I, B, hB, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩⟩,
    ⟨⟨f.comp iso.symm.toHom, hf.comp iso.toEquiv.symm.injective⟩⟩⟩

theorem PH_subset_HP (K : AlgClass.{s, u} sig) : P (H K) ⊆ H (P K) := by
  rintro A ⟨I, D, hD, ⟨iso⟩⟩
  choose B hB f hf using hD
  have hprod : Function.Surjective (productMap f) := Function.Surjective.piMap hf
  exact ⟨NonemptyAlg.pi B, ⟨I, B, hB, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩⟩,
    iso.toHom.comp (productMap f), iso.toEquiv.surjective.comp hprod⟩

end UniversalAlgebra.AlgClass

namespace UniversalAlgebra.SetAlgClass

variable {sig : Signature.{s}} {K L : SetAlgClass.{s, w} sig}

theorem le_H (K : SetAlgClass.{s, w} sig) : K ≤ H K := by
  intro A hA
  exact ⟨A, hA, Hom.id A.algebra, Function.surjective_id⟩

theorem le_S (K : SetAlgClass.{s, w} sig) : K ≤ S K := by
  intro A hA
  exact ⟨A, hA, ⟨⟨Hom.id A.algebra, Function.injective_id⟩⟩⟩

theorem le_P (K : SetAlgClass.{s, w} sig) : K ≤ P K := by
  intro A hA
  exact ⟨PUnit, fun _ => A, fun _ => hA,
    ⟨⟨Equiv.piUnique (fun _ : PUnit => A.Carrier), fun _ _ => rfl⟩⟩⟩

theorem H_mono (h : K ≤ L) : H K ≤ H L := by
  rintro A ⟨B, hB, f, hf⟩
  exact ⟨B, h _ hB, f, hf⟩

theorem S_mono (h : K ≤ L) : S K ≤ S L := by
  rintro A ⟨B, hB, e⟩
  exact ⟨B, h _ hB, e⟩

theorem P_mono (h : K ≤ L) : P K ≤ P L := by
  rintro A ⟨J, B, hB, e⟩
  exact ⟨J, B, fun j => h _ (hB j), e⟩

theorem H_idempotent (K : SetAlgClass.{s, w} sig) : H (H K) = H K := by
  apply le_antisymm _ (le_H (H K))
  rintro A ⟨B, ⟨C, hC, f, hf⟩, g, hg⟩
  exact ⟨C, hC, g.comp f, hg.comp hf⟩

theorem S_idempotent (K : SetAlgClass.{s, w} sig) : S (S K) = S K := by
  apply le_antisymm _ (le_S (S K))
  rintro A ⟨B, ⟨C, hC, ⟨f⟩⟩, ⟨g⟩⟩
  exact ⟨C, hC, ⟨⟨f.val.comp g.val, f.property.comp g.property⟩⟩⟩

theorem P_idempotent (K : SetAlgClass.{s, w} sig) : P (P K) = P K := by
  apply le_antisymm _ (le_P (P K))
  rintro A ⟨I, D, hD, ⟨outer⟩⟩
  -- Select a presentation for each outer index and retain its original factors.
  choose J B hB hIso using hD
  let C (p : Σ i, J i) := B p.1 p.2
  let inner (i : I) := Classical.choice (hIso i)
  let flatten : AlgIso (Algebra.pi (fun p => (C p).algebra))
      (Algebra.pi (fun i => (D i).algebra)) :=
    { toEquiv := (Equiv.piCurry (fun i j => (B i j).Carrier)).trans
        (Equiv.piCongrRight fun i => (inner i).toEquiv)
      map_op' := fun σ a => funext fun i =>
        (inner i).map_op' σ (fun k j => a k ⟨i, j⟩) }
  exact ⟨Σ i, J i, C, fun p => hB p.1 p.2,
    ⟨⟨flatten.toEquiv.trans outer.toEquiv, (outer.toHom.comp flatten.toHom).map_op'⟩⟩⟩

theorem SH_subset_HS (K : SetAlgClass.{s, w} sig) : S (H K) ≤ H (S K) := by
  rintro A ⟨B, ⟨C, hC, f, hf⟩, ⟨e⟩⟩
  let : Nonempty A.Carrier := A.nonempty
  let V := e.val.rangeSubalgebra
  let U := f.preimageSubalgebra hf V
  let M := U.toNonemptyAlg.val.algebra
  let Q : SetAlg.{s, w} sig := SetAlg.ofAlgebra M U.toNonemptyAlg.property
  let code := SetAlg.ofAlgebraIso M U.toNonemptyAlg.property
  let q : Hom M V.toNonemptyAlg.val.algebra :=
    ⟨fun x => ⟨f x.val, x.property⟩, fun σ a => Subtype.ext (f.map_op σ _)⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxU : f x ∈ V.val.val := by
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  have he : Function.Bijective e.val.toRange :=
    ⟨fun _ _ h => e.property (congrArg Subtype.val h), e.val.toRange_surjective⟩
  let r := (e.val.toRange.toAlgIso he).symm
  let incl := IsSubuniverse.inclusion U.val.property
  exact ⟨Q, ⟨C, hC, ⟨⟨incl.comp code.symm.toHom,
    Subtype.val_injective.comp code.toEquiv.symm.injective⟩⟩⟩,
    r.toHom.comp (q.comp code.symm.toHom),
    r.toEquiv.surjective.comp (hq.comp code.toEquiv.symm.surjective)⟩

theorem PS_subset_SP (K : SetAlgClass.{s, w} sig) : P (S K) ≤ S (P K) := by
  rintro A ⟨I, D, hD, ⟨iso⟩⟩
  choose B hB hEmb using hD
  let e (i : I) := Classical.choice (hEmb i)
  let f := productMap (fun i => (e i).val)
  have hf : Function.Injective f := Function.Injective.piMap (fun i => (e i).property)
  let M := Algebra.pi (fun i => (B i).algebra)
  have hM : Nonempty (∀ i, (B i).Carrier) := ⟨fun i => Classical.choice (B i).nonempty⟩
  let Q : SetAlg.{s, w} sig := SetAlg.ofAlgebra M hM
  let code := SetAlg.ofAlgebraIso M hM
  exact ⟨Q, ⟨I, B, hB, ⟨code⟩⟩,
    ⟨⟨code.toHom.comp (f.comp iso.symm.toHom),
      code.toEquiv.injective.comp (hf.comp iso.toEquiv.symm.injective)⟩⟩⟩

theorem PH_subset_HP (K : SetAlgClass.{s, w} sig) : P (H K) ≤ H (P K) := by
  rintro A ⟨I, D, hD, ⟨iso⟩⟩
  choose B hB f hf using hD
  have hprod : Function.Surjective (productMap f) := Function.Surjective.piMap hf
  let M := Algebra.pi (fun i => (B i).algebra)
  have hM : Nonempty (∀ i, (B i).Carrier) := ⟨fun i => Classical.choice (B i).nonempty⟩
  let Q : SetAlg.{s, w} sig := SetAlg.ofAlgebra M hM
  let code := SetAlg.ofAlgebraIso M hM
  exact ⟨Q, ⟨I, B, hB, ⟨code⟩⟩,
    iso.toHom.comp ((productMap f).comp code.symm.toHom),
    iso.toEquiv.surjective.comp (hprod.comp code.toEquiv.symm.surjective)⟩

end UniversalAlgebra.SetAlgClass
