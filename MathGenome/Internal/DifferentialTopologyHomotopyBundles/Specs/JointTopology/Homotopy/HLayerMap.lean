import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open JointTopology.Incidence
universe u
namespace JointTopology.Homotopy.HLayerMap
open HLayer HCG HReplacements.Spec C4_2.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def shiftMap (p : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) : shifted p X ⟶ shifted p Y where
  f i := ((ordinaryFunctor ℤ ℤ).map f).f (i-p)
  comm' i j _ := by
    dsimp [shifted]
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg (fun f => (-1 : ℤ)^p • f) (((ordinaryFunctor ℤ ℤ).map f).comm (i-p) (j-p))

variable {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace Y] (s : C(E,B)) (t : C(T,Y))

def Over (b : C(B,Y)) (F : C(mappingPath s,mappingPath t)) : Prop :=
  ∀ x, pathProj t (F x) = b (pathProj s x)

namespace Spec
def induced : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] (s : C(E,B)) (t : C(T,Y))
    (e : C(E,T)) (b : C(B,Y)), (∀ x, t (e x) = b (s x)) →
    ∃ F, Over s t b F ∧ ∀ x, pathSource t (F x) = e (pathSource s x) ∧
      ∀ r, forgetK (forgetK (F x)).val.2 r = b (forgetK (forgetK x).val.2 r)

def appendTrack : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] (s : C(E,B)) (t : C(T,Y))
    (b c : C(B,Y)) (F : C(mappingPath s,mappingPath t)) (h : Over s t b F)
    (w : ∀ x, Path (b x) (c x)), Continuous (fun q : B × unitInterval => w q.1 q.2) →
    ∃ G, Over s t c G ∧ ∀ x, G x = (forgetK (move t (w (pathProj s x))
      (forgetK.symm ⟨F x,h x⟩))).val
end Spec

variable [CWStructure B] [CWStructure Y] (b : C(B,Y)) (p : ℕ)

def CellularAt : Prop := Set.MapsTo b (skeletonLT B p) (skeletonLT Y p) ∧
  Set.MapsTo b (skeletonLT B (p+1)) (skeletonLT Y (p+1))

def onLayer (F : C(mappingPath s,mappingPath t)) (h : Over s t b F)
    (hb : CellularAt b p) : layer s p ⟶ layer t p where
  map := TopCat.ofHom ⟨fun x => ⟨F x.val, by rw [h]; exact hb.2 x.property⟩,
    by apply Continuous.subtype_mk; exact F.continuous.comp continuous_subtype_val⟩
  mapsTo := by
    intro x hx
    change pathProj t (F x.val) ∈ skeletonLT Y p
    rw [h]
    exact hb.1 hx

structure Disks (a : Cell B p) where
  G : C(↥(Disk p) × unitInterval,Y)
  stage : ∀ q, G q ∈ skeletonLT Y (p+1)
  start : ∀ z, G (z,0) = b (characteristic B p a z)
  fixed : ∀ z : Disk p, ‖z.val‖ = 1 → ∀ r, G (z,r) = b (characteristic B p a z)
  n : ℕ
  D : Family (diskPair p) p n
  c : Fin n → Cell Y p
  rest : ∀ z ∈ D.rest, G (z,1) ∈ skeletonLT Y p
  piece : ∀ i z, G (D.param i z,1) = characteristic Y p (c i) z
  sign : Fin n → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  orientation : Oriented.{u} D sign (LinearEquiv.refl ℤ _)

variable {b p} {a : Cell B p}

/-- The path specifying the lift of each target cell starts at the image
of the source center and follows the image radius then the normalization. -/
def route (d : Disks b p a) (i : Fin d.n) :
    Path (b (characteristic B p a (origin p))) (characteristic Y p (d.c i) (origin p)) :=
  let z := d.D.param i (origin p)
  ((spoke p a z).map b.continuous).trans
    ⟨⟨fun r => d.G (z,r), d.G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      d.start z, d.piece i _⟩

def Comparison (p : ℕ) (η : Chains ℤ (disk p) p)
    (L : ∀ a, shifted p (fiber s p a) ⟶ relC (layer s p)) : Prop :=
  ∀ a, ∃ (g : diskProduct p (fiber s p a) ⟶ layer s p)
    (f : shifted p (fiber s p a) ⟶ relC (diskProduct p (fiber s p a))),
    TransportFormula s p a g ∧ CrossFormula p (fiber s p a) η f ∧
      L a = f ≫ relativeMap (ordinaryFunctor ℤ ℤ) g

namespace Spec
def incidences : Prop :=
  ∀ {B Y : Type u} [TopologicalSpace B] [TopologicalSpace Y] [CWStructure B]
    [CWStructure Y] (b : C(B,Y)) (p : ℕ), CellularAt b p →
      ∀ a : Cell B p, Nonempty (Disks b p a)

def formula : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] [CWStructure B] [CWStructure Y]
    (s : C(E,B)) (t : C(T,Y)) (b : C(B,Y)) (p : ℕ) (hb : CellularAt b p)
    (F : C(mappingPath s,mappingPath t)) (h : Over s t b F)
    (η : Chains ℤ (disk p) p), Fundamental p η →
    ∀ L R, Comparison s p η L → Comparison t p η R →
    ∀ (a : Cell B p) (d : Disks b p a),
    ∃ f : ∀ i, fiber s p a ⟶ fiber t p (d.c i),
      (∀ i x, f i x = move t (route d i)
        (forgetK.symm ⟨F (forgetK x).val, (h _).trans (congrArg b (forgetK x).property)⟩)) ∧
      Nonempty (Homotopy (L a ≫ relativeMap (ordinaryFunctor ℤ ℤ) (onLayer s t b p F h hb))
        (∑ i, d.sign i • (shiftMap p (f i) ≫ R (d.c i))))
end Spec
end JointTopology.Homotopy.HLayerMap
