import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLerayKunneth

noncomputable section
open CategoryTheory P202.Cellular P202Specs.AlexanderWhitney P202Specs.CupProduct
namespace JointTopology.BLerayLocal
universe u w

def fiber (U F : TopCat.{w}) (x : U) : F ⟶ productSpace U F :=
  TopCat.ofHom ⟨fun y => (x,y), continuous_const.prodMk continuous_id⟩

/-- A summand for each j with nonnegative complementary degree. -/
abbrev Index {t : ℕ} (d : Fin t → ℕ) (k : ℕ) :=
  {i : ℕ × Fin t // i.1 + d i.2 = k}

abbrev Coeff (R : Type u) [CommRing R] (U : TopCat.{w}) {t : ℕ}
    (d : Fin t → ℕ) (k : ℕ) (i : Index d k) := H R U i.val.1

def Expected.localIso : Prop :=
  ∀ (R : Type u) [CommRing R] (U F : TopCat.{w}) [CWStructure F]
    [Finite (Σ n, Cell F n)], Module.Free R (HStar R F) → Module.Finite R (HStar R F) →
    ∀ (c : NaturalCohomologyRing.{u,w} R) (t : ℕ) (d : Fin t → ℕ)
      (v : ∀ j, H R (productSpace U F) (d j)),
    (∀ x : U, ∃ b : Module.Basis (Fin t) R (HStar R F), ∀ j,
      b j = DirectSum.of (H R F) (d j) (hPullback R (fiber U F x) (d j) (v j))) →
    ∀ k : ℕ, ∃ e : (DirectSum (Index d k) (Coeff R U d k)) ≃ₗ[R] H R (productSpace U F) k,
      ∀ (p : ℕ) (j : Fin t) (h : p + d j = k) (a : H R U p),
        e (DirectSum.lof R _ (Coeff R U d k) ⟨(p,j), h⟩ a) =
          h ▸ (c.ring (productSpace U F)).product p (d j)
            (hPullback R (firstProjection U F) p a) (v j)

end JointTopology.BLerayLocal
