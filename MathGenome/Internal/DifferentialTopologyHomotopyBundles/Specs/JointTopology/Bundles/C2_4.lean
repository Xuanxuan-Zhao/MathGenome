import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomSum

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory
open Top03Specs.LocalSingular (vertex postcompose)
open scoped TensorProduct
namespace JointTopology.EulerLawsSpec
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems
  EulerSpec ThomSumSpec CupCapSpec
attribute [-instance] AddCommGroup.toIntModule
universe u w

def reverse {X : Type w} [TopologicalSpace X] {L : System.{0,0,w} ℤ X}
    (t : constLine ℤ X ≅ L) : constLine ℤ X ≅ L where
  hom := -t.hom
  inv := -t.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

def reversalType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (R : Type u) [CommRing R] (h : 0 < V.rank) (t : constLine ℤ X ≅ O.system),
    orientedEuler V O R h (reverse t) = -orientedEuler V O R h t

def zeroType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (h : V.rank = 0)
    (R : Type u) [CommRing R], unitTest (zeroEuler V h) ∧
    (∃ a : cycles R (base X) (constLine R X) 0,
      Submodule.Quotient.mk a = signedEuler V R h (Iso.refl _) ∧ ∀ s, a.val.val s = (1 : R)) ∧
    ∀ t : constLine ℤ X ≅ constLine ℤ X,
      signedEuler V R h (reverse t) = -signedEuler V R h t

def nonzeroType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (s : ∀ x, V.E x),
    Continuous (fun x => (⟨x,s x⟩ : V.Total)) → (∀ x, s x ≠ 0) →
    ∀ (R : Type u) [CommRing R],
    (∀ (O : Orientation V) (h : 0 < V.rank),
      integralEuler V O h = 0 ∧ euler V O R h = 0) ∧
    (∀ h : V.rank = 0, zeroEuler V h = 0 ∧ signedEuler V R h (Iso.refl _) = 0)

def oddType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (R : Type u) [CommRing R] (h : 0 < V.rank), Odd V.rank →
    (2 : ℤ) • integralEuler V O h = 0 ∧ (2 : ℤ) • euler V O R h = 0

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
def pulls {R : Type u} [CommRing R] {A : System.{u,u,w} R X} {B : System.{u,u,w} R Y}
    {n m : ℕ} (f : C(X,Y)) (η : A ≅ pullback (TopCat.ofHom f) B) (hr : n = m)
    (c : localH R (base X) A n) (d : localH R (base Y) B m) : Prop :=
  ∃ (a : cycles R (base X) A n) (b : cycles R (base Y) B m),
    Submodule.Quotient.mk a = c ∧ Submodule.Quotient.mk b = d ∧
    a.val.val = cast (congrArg (Cochain (X := TopCat.of X) A) hr.symm)
      (pull (TopCat.ofHom f) (K := B) η.inv m b.val.val)

def naturalType : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (O : Orientation V) (W : VBundle ℝ Y) (D : Orientation W)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x)),
    Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)) →
    ∀ (hr : V.rank = W.rank) (h : 0 < V.rank) (R : Type u) [CommRing R],
    ∃ η : O.system ≅ pullback (TopCat.ofHom f) D.system,
      (∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) = D.fiber (f x) (homologyMap V W f a hr x z)) ∧
      pulls f (B := D.system) η hr (integralEuler V O h) (integralEuler W D (hr ▸ h)) ∧
      pulls f (B := line W D R) (Functor.isoWhiskerRight η (ModuleCat.extendScalars (Int.castRingHom R)))
        hr (euler V O R h) (euler W D R (hr ▸ h))

def zeroPullType : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (W : VBundle ℝ Y) (f : C(X,Y))
    (h : V.rank = 0) (k : W.rank = 0) (R : Type u) [CommRing R],
    pulls f (B := constLine R Y) (Iso.refl (constLine R X)) rfl
      (signedEuler V R h (Iso.refl _)) (signedEuler W R k (Iso.refl _))

def reduceLine (V : VBundle ℝ X) (O : Orientation V) (R : Type u) [CommRing R] :
    Change (X := TopCat.of X) (line V O ℤ) (line V O R) where
  app x := (scalarMap R _).comp (collapse.hom.app (O.system.obj x)).hom.toAddMonoidHom
  comm := by
    intro x y p z
    exact congrArg (scalarMap R _) (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
      (collapse.hom.naturality (O.system.map p))) z)

def sumType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V W : VBundle ℝ X)
    (O : Orientation V) (D : Orientation W) (S : Orientation (V.sum W))
    (h : 0 < V.rank) (k : 0 < W.rank) (l : 0 < (V.sum W).rank) (R : Type u) [CommRing R],
    ∃ (i : S.system ≅ Raw V W O D) (j : line (V.sum W) S ℤ ≅ Lines V W O D)
      (d : Change (X := TopCat.of X) (Lines V W O D)
        (tensor (X := TopCat.of X) (line V O R) (line W D R))),
      Ordered V W O D S i j ∧
      (∀ x a b, d.app x (a ⊗ₜ[ℤ] b) =
        (reduceLine V O R).app x a ⊗ₜ[R] (reduceLine W D R).app x b) ∧
      ∃ (a : cycles R (base X) (line V O R) V.rank)
        (b : cycles R (base X) (line W D R) W.rank)
        (c : cycles ℤ (base X) (line (V.sum W) S ℤ) (V.sum W).rank)
        (e : cycles R (base X) (line (V.sum W) S R) (V.sum W).rank),
        Submodule.Quotient.mk a = euler V O R h ∧ Submodule.Quotient.mk b = euler W D R k ∧
        Submodule.Quotient.mk c = euler _ S ℤ l ∧ Submodule.Quotient.mk e = euler _ S R l ∧
        e.val.val = coMap (reduceLine _ S R) c.val.val ∧
        exactIn (X := TopCat.of X) (tensor (X := TopCat.of X) (line V O R) (line W D R))
          ∅ ∅ (V.sum W).rank (cup (rankEq V W) a.val.val b.val.val -
            coMap d (fun s => j.hom.app ⟨vertex s 0⟩ (c.val.val s)))

/-- The two zero-summand projections are cartesian maps for naturality.
In the canonical degree-zero trivialization the ordered cup is the unitor. -/
def unitType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V W : VBundle ℝ X), V.rank = 0 →
    (∃ a : ∀ x, (V.sum W).E x ≃L[ℝ] W.E x, (∀ x z, a x z = z.2) ∧
      Continuous (fun p : (V.sum W).Total => (⟨p.1,a p.1 p.2⟩ : W.Total))) ∧
    (∃ a : ∀ x, (W.sum V).E x ≃L[ℝ] W.E x, (∀ x z, a x z = z.1) ∧
      Continuous (fun p : (W.sum V).Total => (⟨p.1,a p.1 p.2⟩ : W.Total))) ∧
    ∀ (R : Type u) [CommRing R] (L : System.{u,u,w} R X) (n : ℕ)
      (b : Cochain (X := TopCat.of X) L n) (s : P202Specs.SingularChains.Simplex (TopCat.of X) n),
      cup (X := TopCat.of X) (L := constLine R X) (Nat.zero_add n) (fun _ => (1:R)) b s =
        (1:R) ⊗ₜ[R] b s ∧
      cup (X := TopCat.of X) (K := constLine R X) (Nat.add_zero n) b (fun _ => (1:R)) s =
        b s ⊗ₜ[R] (1:R)
end JointTopology.EulerLawsSpec
