import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.RelativeSingularChains
namespace JointTopology.ThomClassSpec
open BOrientationSpec BundleOrientationSpec LinearSignSpec ThomSpec LocalSystems
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (V : VBundle ℝ X) (O : Orientation V)

abbrev coeff := twist V ℤ O.system
abbrev group := localH ℤ (punctured V) (coeff V O) V.rank
abbrev Lift := ∀ x, H V x ≃ₗ[ℤ] orientationFiber V x
def normalized (e : Lift V) : group V O → Prop :=
  twisted V ℤ O.system (fun x => (e x).symm.trans (O.fiber x))

def uniqueType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V),
    0 < V.rank → ∀ e : Lift V, (∀ x, LiftCompatible V x (e x)) →
      ∃! c, normalized V O e c

variable (W : VBundle ℝ Y) (D : Orientation W) (f : C(X,Y))
  (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
def totalMap (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total))) :
    punctured V ⟶ punctured W where
  map := TopCat.ofHom ⟨_,h⟩
  mapsTo := fun z hz he => hz ((a z.1).injective (he.trans (a z.1).map_zero.symm))

def homologyMap (hr : V.rank = W.rank) (x : X) (z : H V x) : H W (f x) :=
  cast (congrArg (fun n : ℕ => ↥(relativeHomology ℤ ℤ (P202Specs.LocalOrientation.localPair (W.E (f x)) 0) (n : ℤ))) hr)
    ((relativeHomologyFunctor ℤ ℤ (V.rank : ℤ)).map (induced (a x)) z)

/-- A cartesian bundle morphism includes both pullback projections and bundle
isomorphisms. The coefficient identification goes in the forward direction. -/
def naturalType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (O : Orientation V) (W : VBundle ℝ Y) (D : Orientation W)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (hr : V.rank = W.rank), 0 < V.rank →
    ∃ η : O.system ≅ pullback (TopCat.ofHom f) D.system,
      (∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) = D.fiber (f x) (homologyMap V W f a hr x z)) ∧
      ∃ θ : coeff V O ≅ pullback (totalMap V W f a h).map (coeff W D),
        (∀ (p : V.Total) z, θ.hom.app ⟨p⟩ (image V O ℤ p.1 z) =
          image W D ℤ (f p.1) (homologyMap V W f a hr p.1 z)) ∧
        ∀ (e : Lift V) (d : Lift W), (∀ x, LiftCompatible V x (e x)) →
          (∀ y, LiftCompatible W y (d y)) →
          ∀ b : cycles ℤ (punctured W) (coeff W D) W.rank,
            normalized W D d (Submodule.Quotient.mk b) →
            ∃ c : cycles ℤ (punctured V) (coeff V O) V.rank,
              c.val = cast (congrArg (fun n => RelativeCochain (punctured V) (coeff V O) n) hr.symm) (relativePull (totalMap V W f a h)
                (L := coeff V O) (K := coeff W D) θ.inv W.rank b.val) ∧
              normalized V O e (Submodule.Quotient.mk c)

def zeroType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X), V.rank = 0 →
    (punctured V).subspace = ∅ ∧
    ∃! c : localH ℤ (punctured V) (constLine ℤ (punctured V).space) 0,
      ∃ b : cycles ℤ (punctured V) (constLine ℤ (punctured V).space) 0,
        Submodule.Quotient.mk b = c ∧ ∀ s, b.val.val s = (1 : ℤ)

end JointTopology.ThomClassSpec
