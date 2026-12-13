import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRimTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.SlotRealization
open Mot Mot.SmallCategories Mot.Day MotYonedaFree.Transport Operations Transitions
open Invariance SSet RimTransport
variable {F G : SymmetricMonoidal.{v}} (E : SymmetricMonoidal.{v}) {n k : ℕ}
  (φ : Fin n → Option (Fin k)) (f : value F.val 1 ⟶ value G.val 1)
  (a : value F.val n ⟶ value G.val n)

abbrev Bases (F E : SymmetricMonoidal.{v}) {n k : ℕ} (φ : Fin n → Option (Fin k))
    (T : SSet.{v}) := ∀ o, T ⟶ target (value F.val 1) (value E.val 1) (Core.arity φ o)

@[ext] structure Normal (T : SSet.{v}) where
  d : ∀ o, T ⟶ source.{u,v} (value G.val 1) (value E.val 1) (Core.arity φ o)
  b : Bases F E φ T
  H : ∀ o, T ⟶ Mapping Δ[1] (target (value F.val 1) (value E.val 1) (Core.arity φ o))
  startEq : ∀ o, H o ≫ evalAt _ 1 0 = d o ≫ Mixed.onSlot.{u,v} f (value E.val 1) φ o
  endEq : ∀ o, H o ≫ evalAt _ 1 1 = b o

abbrev Data (T : SSet.{v}) := Normal.{u,v} (F := F) (G := G) E φ f T

def Normal.restrict {E : SymmetricMonoidal.{v}} {φ : Fin n → Option (Fin k)}
    {f : value F.val 1 ⟶ value G.val 1} {X T : SSet.{v}}
    (C : Data.{u,v} (F := F) (G := G) E φ f T) (i : X ⟶ T) :
    Data.{u,v} (F := F) (G := G) E φ f X where
  d o := i ≫ C.d o
  b o := i ≫ C.b o
  H o := i ≫ C.H o
  startEq o := by rw [Category.assoc,C.startEq,Category.assoc]
  endEq o := by rw [Category.assoc,C.endEq]

def coord (F E : SymmetricMonoidal.{v}) (n k : ℕ) :
    Mapping (power (value F.val 1) n) (power (value E.val 1) k) ⟶
      Mapping (value F.val n) (value E.val k) :=
  (MonoidalClosed.pre (segalMap F.val n)).app _ ≫ (ihom _).map (chart E k)

structure Rule where
  base : ∀ {T : SSet.{v}}, Bases F E φ T → (T ⟶ Active.space (value F.val n) (value E.val k))
  base_eq : ∀ {T : SSet.{v}} (b : Bases F E φ T),
    base b ≫ (core _).ι = Core.bundleMap φ b ≫ coord F E n k
  run : ∀ {T : SSet.{v}}, Data.{u,v} (F := F) (G := G) E φ f T →
    Comparison (Active.pull (value E.val k) a) T
  run_b : ∀ {T : SSet.{v}} (C : Data.{u,v} (F := F) (G := G) E φ f T), (run C).b = base C.b
  run_d : ∀ {T : SSet.{v}} (C : Data.{u,v} (F := F) (G := G) E φ f T),
    (run C).d ≫ (core _).ι = Core.realizeMap φ C.d ≫ coord G E n k
  natural : ∀ {X T : SSet.{v}} (C : Data.{u,v} (F := F) (G := G) E φ f T) (i : X ⟶ T),
    (run C).restrict i = run (C.restrict i)

def Lifts (r : Rule.{u,v} (F := F) (G := G) E φ f a) : Prop :=
  ∀ {T : SSet.{v}} (S : T.Subcomplex) (C : Data.{u,v} (F := F) (G := G) E φ f S.toSSet)
    (b : Bases F E φ T), (∀ o, S.ι ≫ b o = C.b o) →
    ∀ (R : Comparison (Active.pull (value E.val k) a) S.toSSet)
      (b₀ : T ⟶ Active.space (value F.val n) (value E.val k))
      (L : T ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val k)),
      ι₀ ≫ L = b₀ → ι₁ ≫ L = r.base b →
    ∀ J : Comparison (Active.pull (value E.val k) a) (S.toSSet ⊗ Δ[1]),
      J.b = (S.ι ▷ Δ[1]) ≫ L → J.restrict ι₀ = R → J.restrict ι₁ = r.run C →
    ∃ (D : Data.{u,v} (F := F) (G := G) E φ f T)
      (W : Comparison (Active.pull (value E.val k) a) (T ⊗ Δ[1])),
      D.b = b ∧ D.restrict S.ι = C ∧ W.b = L ∧ W.restrict ι₁ = r.run D ∧
      W.restrict (S.ι ▷ Δ[1]) = J ∧ (W.restrict ι₀).b = b₀ ∧ (W.restrict ι₀).restrict S.ι = R

def Expected.realization : Prop :=
  ∀ {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1}, component (F := F) (G := G) j f →
    Presentable.{v,u} (value E.val 1) →
    (∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m)) →
    ∀ {n k : ℕ} (φ : Fin n → Option (Fin k)) {a : value F.val n ⟶ value G.val n},
    Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a →
    ∃ r : Rule.{u,v} (F := F) (G := G) E φ f a, Lifts E φ f a r

end GeoVolumeTwo.MotDay.Restriction.SlotRealization
