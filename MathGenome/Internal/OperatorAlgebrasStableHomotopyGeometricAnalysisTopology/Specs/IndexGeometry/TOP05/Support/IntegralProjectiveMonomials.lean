import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FinitePowers

noncomputable section
open CategoryTheory JointTopology.Bundles Projective P202Specs.CupProduct
namespace IndexGeometry.TOP05.IntegralProjectiveMonomials
open FinitePowersSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Tuple (U : TopCat.{0}) (r : ℕ) := Fin r → C(U, LineSpaces.Infinite ℂ)

structure Data where
  μ : NaturalCohomologyRing.{0,0} ℤ
  v : H ℤ ComplexProjectiveSpec.limitSpace 2
  mon : ∀ {U : TopCat.{0}} {r : ℕ}, Tuple U r → (a : Exp r) → (s : ℕ) →
    weight a = (s : ℤ) → H ℤ U s
  formula : ∀ {U : TopCat.{0}} {r : ℕ} (c : Tuple U r) a s h,
    letI := (μ.ring U).gradedRing
    DirectSum.of _ s (mon c a s h) =
      (List.ofFn fun i => (DirectSum.of (H ℤ U) 2
        (hPullback ℤ (TopCat.ofHom (c i)) 2 v)) ^ a i).prod
  natural : ∀ {U V : TopCat.{0}} {r : ℕ} (f : V ⟶ U) (c : Tuple U r) (b : Tuple V r),
    (∀ i, ((c i).comp f.hom).Homotopic (b i)) → ∀ a s h,
    hPullback ℤ f s (mon c a s h) = mon b a s h
  diagonal : ∀ {U V : TopCat.{0}} {r : ℕ} (f : V ⟶ U) (c : Tuple U (r+r)) (b : Tuple V r),
    (∀ i, ((c i).comp f.hom).Homotopic (Fin.append b b i)) →
    ∀ (a d : Exp r) s h k,
    hPullback ℤ f s (mon c (Fin.append a d) s h) = mon b (a+d) s k
  vanish : ∀ {U : TopCat.{0}} {r : ℕ} (c : Tuple U r) a s h (i : Fin r) (m : ℕ),
    m < a i → ∀ g : C(U, Lines ℂ m), c i = (ComplexProjectiveSpec.stage m).comp g →
    mon c a s h = 0
  span : ∀ {U : TopCat.{0}} {r N : ℕ} (c : Tuple U r)
    (e : U ≃ₜ (Fin r → Lines ℂ N)),
    (∀ i z, c i z = ComplexProjectiveSpec.stage N (e z i)) → ∀ s,
    Submodule.span ℤ {x : H ℤ U s | ∃ (a : Exp r) (h : weight a = (s : ℤ)),
      (∀ i, a i ≤ N) ∧ x = mon c a s h} = ⊤

def existence : Prop := Nonempty Data
end IndexGeometry.TOP05.IntegralProjectiveMonomials
