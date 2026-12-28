import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReductions
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_10

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.CupProduct
namespace JointTopology.SphereRank
open Bundles Bundles.Frames Bundles.Reductions Specs.Geo0702.Core.Principal
open BOrientationSpec BundleOrientationSpec EulerSpec SphereGysinSpec Characteristic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X]

structure Plane (X : Type) [TopologicalSpace X] where
  V : VBundle ℝ X
  g : V.Metric
  O : Orientation V
  t : constLine ℤ X ≅ O.system

abbrev SO (n : ℕ) := ↥(special ℝ n)

def positive (A : Plane X) (x : X) (b : BOrientationSpec.Frame A.V x) : Prop :=
  LinearSignSpec.Oriented ℤ b 1 ((A.O.fiber x).symm (A.t.hom.app ⟨x⟩ (1 : ℤ)))

structure Model (A : Plane X) (n : ℕ) (P : Type) [TopologicalSpace P] where
  B : PrincipalBundle (SO n) X P
  num : NumerablePrincipal B
  link : FrameEquivalence.Link
    ((isometryGroup ℝ n).subtype.comp (special ℝ n).subtype) B A.V (some A.g)
  oriented : ∀ p, ∃ b : BOrientationSpec.Frame A.V (B.proj p), positive A _ b ∧
    ∀ v, link.ev p v = ⟨B.proj p,b (WithLp.toLp 2 (fun i => v (Fin.cast link.rank i)))⟩

abbrev Sph (A : Plane X) := Space A.V A.g
abbrev j (A : Plane X) : C(Sph A,X) := (piS A.V A.g).hom
abbrev L (A : Plane X) := VBundle.trivial ℝ (Sph A) 1

variable (A : Plane X) (D : Plane (Sph A))

def Anti (a : C(Sph A,Sph A)) : Prop :=
  ∀ z, (a z).val.val = (⟨z.val.val.1,-z.val.val.2⟩ : A.V.Total)

def antipodalType : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (U : Plane Y),
    ∃ a : C(Sph U,Sph U), Anti U a ∧ Function.Involutive a ∧ (j U).comp a = j U

/-- The line is stored last for integral stability. The ordered frame
condition below puts its positive unit vector first. -/
structure Splitting where
  rank : (D.V.sum (L A)).rank = (A.V.pullback (j A)).rank
  iso : D.V.sum (L A) |>.Iso (A.V.pullback (j A))
  first : ∀ z (u : Fin 1 → ℝ), iso.equiv z (0,u) = u 0 • z.val.val.2
  perp : ∀ z w, A.g.inner (j A z) z.val.val.2 (iso.equiv z (w,0)) = 0
  metric : ∀ z w v, A.g.inner (j A z) (iso.equiv z (w,0)) (iso.equiv z (v,0)) =
    D.g.inner z w v

def generator (U : Plane X) (x : X) :=
  (U.O.fiber x).symm (U.t.hom.app ⟨x⟩ (1 : ℤ))

structure Reflection (F : Splitting A D) (a : C(Sph A,Sph A)) where
  anti : Anti A a
  fiber : ∀ z, D.V.E z ≃L[ℝ] D.V.E (a z)
  cont : Continuous (fun p : D.V.Total => (⟨a p.1,fiber _ p.2⟩ : D.V.Total))
  fixed : ∀ z w, (⟨j A (a z),F.iso.equiv (a z) (fiber z w,0)⟩ : A.V.Total) =
    ⟨j A z,F.iso.equiv z (w,0)⟩
  sign : ∀ z, ThomClassSpec.homologyMap D.V D.V a fiber rfl z (generator D z) =
    -generator D (a z)

def universalType : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (U : Plane Y) (P : Type) (_ : TopologicalSpace P) (_ : ContractibleSpace P),
    Nonempty (Model U n P)

def stepType : Prop :=
  ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P]
    [ContractibleSpace P] (n : ℕ), 0 < n → ∀ (U : Plane Y) (M : Model U (n+1) P),
    T2Space (Sph U) ∧ ∃ (W : Plane (Sph U)) (N : Model W n P) (F : Splitting U W),
      (∀ p, j U (N.B.proj p) = M.B.proj p) ∧
      (∀ p (r : ℝ) (v : Fin n → ℝ),
        let w := N.link.ev p v
        (⟨j U w.1,F.iso.equiv w.1 (w.2,fun _ => r)⟩ : U.V.Total) =
          M.link.ev p (Fin.cons r v)) ∧
      ∀ a, Anti U a → Nonempty (Reflection U W F a)

def stableType : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (U : Plane Y) (W : Plane (Sph U))
    (_ : Splitting U W) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (C : Complexification U.V) (B : Complexification W.V) (i : ℕ),
    hPullback ℤ (piS U.V U.g) _ (pontryaginValue μ C i) = pontryaginValue μ B i ∧
    ∀ a, Anti U a →
      hPullback ℤ (TopCat.ofHom a) _ (pontryaginValue μ B i) = pontryaginValue μ B i

def eulerType : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (U : Plane Y) (W : Plane (Sph U))
    (F : Splitting U W) (a : C(Sph U,Sph U)) (_ : Reflection U W F a)
    (h : 0 < W.V.rank) (R : Type) [CommRing R],
    let e := orientedEuler W.V W.O R h W.t
    EulerLawsSpec.pulls a (B := constLine R (Sph U)) (Iso.refl (constLine R (Sph U))) rfl (-e) e

def gysinType : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (U : Plane Y) (h : 0 < U.V.rank)
    (R : Type) [CommRing R],
    let M := constLine R Y
    ∃ (G : Maps U.V U.g U.O M)
      (E : ∀ q, ordinary R Y q ≃ₗ[R] Coh (T U.V U.O M) q),
      Laws U.V U.g U.O M G h ∧
      ∃ c : Z M U.V.rank, cl c = orientedEuler U.V U.O R h U.t ∧
      ∀ q (b : Z M q),
        ∃ d : Z M (q+U.V.rank), d.val.val = left (L := M) b.val.val c.val.val ∧
          G.mul q (E q (cl b)) = cl d

end JointTopology.SphereRank
