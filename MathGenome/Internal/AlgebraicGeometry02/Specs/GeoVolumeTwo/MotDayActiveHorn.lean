import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayActiveRestriction


open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Active
open Mot Mot.Day Mot.SmallCategories MotYonedaFree MotYonedaFree.Transport
open SSet Operations Transitions

def hornEdge {m : ℕ} (hm : 3 ≤ m) (H : (Λ[m,0] : SSet) ⟶ Categories.{v})
    (i k : Fin (m+1)) (h : i ≤ k) : Relations.Arrow Categories.{v} :=
  H.app _ (horn.edge₃ m 0 i k h hm)

def Expected.pairedHorn : Prop :=
  ∀ {G F : SymmetricMonoidal.{v}} {D : SSet.{v}} {n : ℕ} [D.Quasicategory] {j : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hy : CategoricalEquivalence (restriction.{u,v} f D n))
    {a : value F.val n ⟶ value G.val n}
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a)
    {m : ℕ} (hm : 3 ≤ m) (H : (Λ[m,0] : SSet) ⟶ Categories.{v})
    (i k : Fin (m+1)) (_hi : i.val = 1) (_hk : k.val = 2)
    (_e : Monoidal.Realizes (hornEdge hm H 0 i (Fin.zero_le _)) a)
    (_last : ((hornEdge hm H i (Fin.last m) (Fin.le_last _)).ob 1).val = D)
    (p : value G.val n ⟶ D)
    (_ep : Monoidal.Realizes (hornEdge hm H i (Fin.last m) (Fin.le_last _)) p)
    (_hp : condition.{u,v} G D n (Named p))
    (_comp : m = 3 → ∃ (B : SSet.{v}) (q : value G.val n ⟶ B) (r : B ⟶ D),
      Monoidal.Realizes (hornEdge hm H i k (by omega)) q ∧
      Monoidal.Realizes (hornEdge hm H k (Fin.last m) (Fin.le_last _)) r ∧
      condition.{u,v} G D n (Named (q ≫ r))),
    ∃ σ : Δ[m] ⟶ Categories.{v}, H = (horn m 0).ι ≫ σ

end GeoVolumeTwo.MotDay.Restriction.Active
