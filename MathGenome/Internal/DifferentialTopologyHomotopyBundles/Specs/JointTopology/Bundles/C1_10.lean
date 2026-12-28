import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGridTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_7

noncomputable section
namespace JointTopology.Bundles.Lifting
open Specs.Geo0702.Core.Principal SmoothManifolds.ModelData Reduction
open JointTopology.Homotopy.HCG JointTopology.Homotopy.HCG.Spec
open JointTopology.Homotopy.HReplacements.Spec
open scoped unitInterval
universe u
variable {E Y : Type u} [TopologicalSpace E] [TopologicalSpace Y]

abbrev PathsTo (r : C(E,Y)) (b : Y) :=
  {z : E × C(I,Y) // z.2 0 = r z.1 ∧ z.2 1 = b}

def comparison (r : C(E,Y)) (b : Y) : Prop :=
  let A := Grid.Fiber r b
  let Z := PathsTo r b
  let i : A → Z := fun x => ⟨(x.val,ContinuousMap.const I b),x.property.symm,rfl⟩
  let k : hofib r b → Z := fun z =>
    ⟨((forgetK (forgetK z).val).val.1,forgetK (forgetK (forgetK z).val).val.2),
      (forgetK (forgetK z).val).property,(forgetK z).property⟩
  (∃ e : hofib r b ≃ₜ K Z, ∀ z, forgetK (e z) = k z) ∧
  Continuous i ∧ Continuous (fun x : K A => forgetK.symm (i (forgetK x))) ∧
  ∃ (p : C(Z,A)) (h : C(Z × I,Z)),
    (∀ x, p (i x) = x) ∧ (∀ z, h (z,0) = z) ∧ (∀ z, h (z,1) = i (p z)) ∧
    (∀ x t, h (i x,t) = i x) ∧
    Continuous (fun z : K Z => forgetK.symm (p (forgetK z))) ∧
    Continuous (fun z : kProd (K Z) I =>
      forgetK.symm (h (forgetK (forgetK z).1,(forgetK z).2)))

def liftsType : Prop :=
  reductionType.{u} ∧
  ∀ {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    (S : Manifold n .euclidean G), LieStructure S →
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (U : PrincipalBundle G (BG G) (EG G)), U.proj = EG.proj →
    U.action = EG.action G → NumerablePrincipal U →
    ∃ (r : C(Space U H,BG G)) (L : OrdinaryBundle (G ⧸ H) (BG G) (Space U H)),
      ⇑r = proj U H ∧ L.proj = ⇑r ∧ NumerableBundle L ∧
      (∀ b, comparison r b) ∧
      ∀ {X P : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace P]
        (B : PrincipalBundle G X P) (f : C(X,BG G))
        (e : PrincipalIso B (pullback U f f.continuous)),
        (∃ m : Sections B H ≃ {g : C(X,Space U H) // r.comp g = f},
          ∀ s p, s.val (B.proj p) = Quotient.mk (orbits B H) p →
            (m s).val (B.proj p) = Quotient.mk (orbits U H) (e.toHomeomorph p).val.2) ∧
        (Nonempty (Subbundles B H) ↔ ∃ g, (r.comp g).Homotopic f) ∧
        (Nonempty (Subbundles B H) ↔ ∃ g : C(X,BG H),
          ((BG.map (⟨H.subtype,continuous_subtype_val⟩ : ContinuousMonoidHom H G)).comp g).Homotopic f)

end JointTopology.Bundles.Lifting
