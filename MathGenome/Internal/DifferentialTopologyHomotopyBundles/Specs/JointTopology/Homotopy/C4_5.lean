import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCo

noncomputable section
open CategoryTheory P202.Cellular JointTopology.HPages JointTopology.Compare
universe u v
namespace JointTopology.Homotopy.C4_5
open HCG HCG.Spec HReplacements.Spec HFiberWeak.Spec HFiberSystem.Spec HSerreCo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (X : BaseMap.{u})
def identityBase : BaseMap.{u} where
  E := X.B
  B := X.B
  s := .id _
  serre := fun _ h _ e => ⟨h, fun y => (e y).symm, fun _ _ => rfl⟩
  dim := X.dim
  full := X.full

def projection : Square X (identityBase X) := ⟨X.s,.id _,fun _ => rfl⟩

variable {X} {M : Type v} [AddCommGroup M] {a : pairsType.{0,max u v,u}}

/-- The ordinary pullback, expressed on cycle representatives. -/
def Pulls {U V : TopCat.{u}} (f : U ⟶ V) (i : ℤ) (x : Coh M V i) (y : Coh M U i) :=
  ∃ z : cocycles M V i, ∃ w : cocycles M U i,
    x = QuotientAddGroup.mk z ∧ y = QuotientAddGroup.mk w ∧ w.val = pull M f i z.val

/-- The two classes come from the same permanent cycle on the replacement. -/
def Links (S : Sequence X M a) (p i : ℤ) (x : Coh M X.E i) (y : (complex S.h).E 2 p i) :=
  ∃ z : cocycles M (P X) i, ∃ w : (complex S.h).Z 2 p i,
    Pulls S.src i x (QuotientAddGroup.mk z) ∧ w.val = z.val ∧ y = QuotientAddGroup.mk w

def Bottom (S : Sequence X M a) (T : Sequence (identityBase X) M a) (m : Pages S T) :=
  (∀ b, PathConnectedSpace (Fiber X.s b)) → ∀ p : ℕ,
  ∃ e : Coh M X.B (-p) ≃+ (complex T.h).E 2 (-p) (-p),
    (∀ x, Links T (-p) (-p) x (e x)) ∧
    Function.Bijective (m 2 (-p) (-p)) ∧
    ∀ x y, Links S (-p) (-p) y (m 2 (-p) (-p) (e x)) ↔
      Pulls (TopCat.ofHom X.s) (-p) x y

/-- Evaluate the zero column by the map from the fiber over a point.
The point comparison has just one filtration layer. -/
def Column (S : ∀ X : BaseMap.{u}, Sequence X M a)
    (t : ∀ {X Y}, Square X Y → Pages (S X) (S Y)) (X : BaseMap.{u}) :=
  ConnectedSpace X.B → ∀ b : X.B,
  ∃ (Y : BaseMap.{u}) (f : Square Y X) (j : Y.E ≅ TopCat.of (Fiber X.s b)),
    Y.dim = 0 ∧ Nonempty Y.B ∧ Subsingleton Y.B ∧ (∀ y, f.b y = b) ∧
    (∀ y, f.e y = (forgetK (j.hom y)).val) ∧
    ∀ q : ℕ, ∃ e : Coh M Y.E (-q) ≃+ (complex (S Y).h).E 2 0 (-q),
      (∀ y, Links (S Y) 0 (-q) y (e y)) ∧
      ∀ x : Coh M X.E (-q), ∃ z, Links (S X) 0 (-q) x z ∧
        Pulls (TopCat.ofHom f.e) (-q) x (e.symm (t f 2 0 (-q) z))

/-- Restriction extends along the constant-path fiber equivalence to
a class fixed by every inverse loop transport. -/
def Fixed (S : Sequence X M a) :=
  ∀ b : X.B, ∃ (i : TopCat.of (hofib X.s b) ⟶ X.E)
    (j : C(Fiber X.s b,hofib X.s b)), Constant X.s b j ∧
    (∀ y, i y = pathSource X.s (forgetK y).val) ∧
    (∀ y, i (j y) = (forgetK y).val) ∧
    ∀ q : ℕ, IsIso ((D M q).map (TopCat.ofHom j).op) ∧
      ∀ x : Coh M X.E (-q), ∃ y, Pulls i (-q) x y ∧
        ∀ g : Path b b, Pulls (TopCat.ofHom (S.U g.symm)) (-q) y y

def result : Prop :=
  FilteredChain.boundedFiltrations.{max u v} ∧
  ∃ a : pairsType.{0,max u v,u}, ∀ (M : Type v) [AddCommGroup M],
    ∃ (S : ∀ X : BaseMap.{u}, Sequence X M a)
      (e : ∀ X, Second a (S X).h (S X).act)
      (t : ∀ {X Y}, Square X Y → Pages (S X) (S Y)),
      (∀ X, Abuts (S X)) ∧
      (∀ {X Y} (f : Square X Y), Natural (S X) (S Y) f (e X) (e Y) (t f)) ∧
      (∀ X r p i, 2 ≤ r → ∀ z, (t (ident X)) r p i z = z) ∧
      (∀ {X Y Z} (f : Square X Y) (g : Square Y Z) r p i, 2 ≤ r → ∀ z,
        (t (compose f g)) r p i z = (t f) r p i ((t g) r p i z)) ∧
      (∀ X, Bottom (S X) (S (identityBase X)) (t (projection X))) ∧
      (∀ X, Column S t X) ∧ ∀ X, Fixed (S X)
end JointTopology.Homotopy.C4_5
