import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeEZ
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.ProductPairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.QuotientEZ
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs
open Top03Specs.QuotientEZ (Comparison)
open Top03Specs.RelativeEZ
open Top03Specs.TensorQuotient (tensorProjection)

namespace Top03.Products

universe u v

private theorem isomorphisms_of_homotopyEquiv
    {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{max u v} R) ℤ}
    (e : HomotopyEquiv K L) : InducesIsomorphisms e.hom := by
  intro n
  constructor
  · change IsIso (e.toHomologyIso n).hom
    infer_instance
  · change IsIso ((P202.CohomologyExcisionMV.dualHomotopyEquiv R R e).toHomologyIso n).hom
    infer_instance

private theorem naturalSquare_of_chain
    {R : Type u} [CommRing R] {K L K' L' : ChainComplex (ModuleCat.{max u v} R) ℤ}
    {α : K ⟶ L} {α' : K' ⟶ L'} {k : K ⟶ K'} {l : L ⟶ L'}
    (h : k ≫ α' = α ≫ l) : NaturalSquare α α' k l where
  chain := h
  homology n := by rw [← homologyMap_comp, ← homologyMap_comp, h]
  cohomology n := by
    have hdual : dualMap l ≫ dualMap α = dualMap α' ≫ dualMap k := by
      let F := dualComplexFunctor R R (.down ℤ)
      change F.map l.op ≫ F.map α.op = F.map α'.op ≫ F.map k.op
      rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]
    rw [← homologyMap_comp, ← homologyMap_comp, hdual]

private theorem quotient_homotopy (R : Type u) [CommRing R]
    (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
    ∃ h : HomotopyEquiv (Sum R P Q) (Union R P Q), h.hom = toUnion R P Q := by
  let D := Top03.Products.Expected.productSubspaces P Q
  change ∃ h : HomotopyEquiv (P202Specs.RelativeCupProduct.sumQuotient R D)
    (ordinary R R D.unionPair), h.hom = P202Specs.RelativeCupProduct.sumToUnion R D
  have (n : ℤ) : Projective ((ordinary R R D.unionPair).X n) :=
    P202.RelativeCupProduct.ordinary_relative_projective R D.unionPair n
  have := P202.RelativeCupProduct.sumToUnion_quasiIso R D (productSubspaces_isOpen P Q hP hQ)
  exact P202.CohomologyExcisionMV.projective_comparison_homotopy R
    ⟨0, P202.RelativeCupProduct.sumQuotient_negative R D⟩
    ⟨0, fun n hn => (P202.RelativeSingularChains.ordinary_negative R R D.unionPair n hn).1⟩
    (P202Specs.RelativeCupProduct.sumToUnion R D)

private def aw_equiv (R : Type u) [CommRing R] (e : Comparison.{u,v} R) (P Q : Pair.{v}) :
    HomotopyEquiv (Sum R P Q) (Top03Specs.QuotientEZ.relativeTensor R P Q) :=
  ⟨e.aw P Q, e.shuffle P Q, e.aw_shuffle P Q, e.shuffle_aw P Q⟩

private theorem relativeEZ_of_comparison (R : Type u) [CommRing R] (e : Comparison.{u,v} R) :
    Result R e := by
  have hq := quotient_homotopy R
  have hs (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
      ∃ h : HomotopyEquiv _ _, h.hom = Top03Specs.RelativeEZ.relativeShuffle R e P Q := by
    obtain ⟨q, heq⟩ := hq P Q hP hQ
    refine ⟨(aw_equiv R e P Q).symm.trans q, ?_⟩
    change e.shuffle P Q ≫ q.hom = e.shuffle P Q ≫ toUnion R P Q
    rw [heq]
  have hn {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
      sumMap R f g ≫ toUnion R P' Q' = toUnion R P Q ≫ unionMap R f g :=
    P202.RelativeCupProduct.sumChainMap_union R (Top03.Products.Expected.productPairMap f g)
  refine
    { quotient_homotopy := hq
      shuffle_homotopy := hs
      shuffle_projection := ?_
      aw_isomorphisms := fun P Q => isomorphisms_of_homotopyEquiv (aw_equiv R e P Q)
      quotientShuffle_isomorphisms := fun P Q => isomorphisms_of_homotopyEquiv
        (aw_equiv R e P Q).symm
      quotient_isomorphisms := ?_
      shuffle_isomorphisms := ?_
      aw_natural := fun f g => naturalSquare_of_chain (e.aw_natural f g)
      quotientShuffle_natural := fun f g => naturalSquare_of_chain (e.shuffle_natural f g)
      quotient_natural := fun f g => naturalSquare_of_chain (hn f g)
      shuffle_natural := ?_ }
  · intro P Q
    unfold Top03Specs.RelativeEZ.relativeShuffle
    rw [← Category.assoc, e.shuffle_projection]
    erw [Category.assoc, cokernel.π_desc]
    rfl
  · intro P Q hP hQ
    obtain ⟨q, heq⟩ := hq P Q hP hQ
    rw [← heq]
    exact isomorphisms_of_homotopyEquiv q
  · intro P Q hP hQ
    obtain ⟨s, hes⟩ := hs P Q hP hQ
    rw [← hes]
    exact isomorphisms_of_homotopyEquiv s
  · intro P P' Q Q' f g
    apply naturalSquare_of_chain
    unfold Top03Specs.RelativeEZ.relativeShuffle
    rw [← Category.assoc, e.shuffle_natural, Category.assoc, hn, Category.assoc]

def relativeShuffle_conditional : relativeShuffle_type.{u,v} :=
  Top03Specs.RelativeEZ.relativeShuffle

theorem relativeEZ_conditional (h : Top03Specs.QuotientEZ.comparison_type.{u,v}) :
    relativeEZ_type.{u,v} := by
  intro R _
  exact ⟨h R, relativeEZ_of_comparison R⟩

end Top03.Products

universe v8_closure_248225dc55248778_u0 v8_closure_248225dc55248778_u1
theorem _root_.«Top03».«Products».«relativeEZ» : _root_.«Top03Specs».«RelativeEZ».«relativeEZ_type».{v8_closure_248225dc55248778_u0, v8_closure_248225dc55248778_u1} :=
  @_root_.«Top03».«Products».«relativeEZ_conditional».{v8_closure_248225dc55248778_u0, v8_closure_248225dc55248778_u1} (@_root_.«Top03».«Products».«quotientEZ_exists».{v8_closure_248225dc55248778_u0, v8_closure_248225dc55248778_u1})
noncomputable def _root_.«Top03».«Products».«relativeShuffle» : _root_.«Top03Specs».«RelativeEZ».«relativeShuffle_type».{v8_closure_248225dc55248778_u0, v8_closure_248225dc55248778_u1} :=
  @_root_.«Top03».«Products».«relativeShuffle_conditional».{v8_closure_248225dc55248778_u0, v8_closure_248225dc55248778_u1}
