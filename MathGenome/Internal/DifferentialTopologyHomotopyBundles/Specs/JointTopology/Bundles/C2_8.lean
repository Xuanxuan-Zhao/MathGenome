import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLerayLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal

noncomputable section
open CategoryTheory P202.Cellular P202Specs.CupProduct
open JointTopology.BLerayLocal JointTopology.Bundles
namespace JointTopology.LerayHirsch
universe u w

abbrev projection {X Y F : TopCat.{w}} (B : OrdinaryBundle F X Y) : Y ⟶ X :=
  TopCat.ofHom ⟨B.proj, B.continuous_proj⟩

abbrev Fibre {X Y F : TopCat.{w}} (B : OrdinaryBundle F X Y) (x : X) :=
  TopCat.of {y : Y // B.proj y = x}

def inclusion {X Y F : TopCat.{w}} (B : OrdinaryBundle F X Y) (x : X) : Fibre B x ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def Expected.lerayHirsch : Prop :=
  ∀ (R : Type u) [CommRing R] (X Y F : TopCat.{w}) [CWStructure F]
    [Finite (Σ n, Cell F n)], Module.Free R (HStar R F) → Module.Finite R (HStar R F) →
    ∀ (B : OrdinaryBundle F X Y) (t : ℕ) (d : Fin t → ℕ) (v : ∀ j, H R Y (d j)),
    (∀ x : X, ∃ b : Module.Basis (Fin t) R (HStar R (Fibre B x)), ∀ j,
      b j = DirectSum.of (H R (Fibre B x)) (d j)
        (hPullback R (inclusion B x) (d j) (v j))) →
    Nonempty (NaturalCohomologyRing.{u,w} R) ∧
    ∀ (c : NaturalCohomologyRing.{u,w} R) (k : ℕ),
      ∃ e : (DirectSum (Index d k) (Coeff R X d k)) ≃ₗ[R] H R Y k,
      ∀ (p : ℕ) (j : Fin t) (h : p + d j = k) (a : H R X p),
        e (DirectSum.lof R _ (Coeff R X d k) ⟨(p,j), h⟩ a) =
          h ▸ (c.ring Y).product p (d j) (hPullback R (projection B) p a) (v j)

end JointTopology.LerayHirsch
