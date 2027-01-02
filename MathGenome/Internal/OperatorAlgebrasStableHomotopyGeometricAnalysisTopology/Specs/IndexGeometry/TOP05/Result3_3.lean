import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Gluing

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP05.RelativeSequence
open BundleKSpec GluingSpec
universe u
variable {A X B : BasedSpace.{u}}

abbrev R (X : BasedSpace.{u}) := reduced ℂ X

def Induced (f : BasedMap A X) (p : R X →+ R A) : Prop :=
  ∃ P : BundleKSpec.Group ℂ X →+ BundleKSpec.Group ℂ A,
    (∀ E, P (ofBundle E) = ofBundle (E.pullback f.hom)) ∧
    ∀ z : R X, (p z).val = P z.val

def KExact (f : BasedMap A X) (g : BasedMap X B) : Prop :=
  ∃ (p : R X →+ R A) (q : R B →+ R X), Induced f p ∧ Induced g q ∧
    ∀ z, p z = 0 ↔ ∃ w, q w = z

def AllStages : ∀ {A X B : BasedSpace.{u}}, BasedMap A X → BasedMap X B → ℕ → Prop
  | _, _, _, f, g, 0 => KExact f g
  | _, _, _, f, g, n+1 => AllStages (suspMap f) (suspMap g) n

abbrev pointed (T : Type u) [TopologicalSpace T] := Spaces.plus (TopCat.of T)

variable {T : Type u} [TopologicalSpace T] {D : Set T}

def extend (f : C(T,X)) : BasedMap (pointed T) X :=
  ⟨⟨Sum.elim f (fun _ => X.point),continuous_sum_dom.mpr ⟨f.continuous,continuous_const⟩⟩,rfl⟩

def incl (D : Set T) : BasedMap (pointed D) (pointed T) :=
  extend ⟨fun x => Sum.inl x.val,continuous_inl.comp continuous_subtype_val⟩

def restricts (T : Type u) [TopologicalSpace T] (e : R (pointed T) ≃+ BundleKSpec.Group ℂ T) : Prop :=
  ∃ P : BundleKSpec.Group ℂ (pointed T) →+ BundleKSpec.Group ℂ T,
    (∀ E, P (ofBundle E) = ofBundle (E.pullback (⟨Sum.inl,continuous_inl⟩ : C(T,pointed T)))) ∧
    ∀ z, e z = P z.val

def sequenceType : Prop :=
  ∀ {T : Type u} [TopologicalSpace T] [T2Space T] [CompactSpace T] [CWStructure T]
    (S : Subcomplex T) (h : IsClosed S.carrier),
    let D := S.carrier
    let i := incl D
    let j := extend (collapse D h)
    ∃ (q : BasedMap (mappingCone i) (pairSpace D h))
      (r : BasedMap (pairSpace D h) (mappingCone i))
      (b : BasedMap (mappingCone i) (suspension (pointed D))),
      q.comp (coneInclusion i) = j ∧ (∀ t a, q (coneCylinder i (t,a)) = (pairSpace D h).point) ∧
      (q.hom.comp r.hom).HomotopicRel (ContinuousMap.id _) {(pairSpace D h).point} ∧
      CofiberSpec.Boundary i b ∧
      (∀ n, AllStages i j n ∧ AllStages j (b.comp r) n ∧ AllStages (b.comp r) (suspMap i) n) ∧
      ∃ (e : R (pointed T) ≃+ K0 T) (a : R (pointed D) ≃+ BundleKSpec.Group ℂ D)
        (p : R (pointed T) →+ R (pointed D)) (v : R (pairSpace D h) →+ R (pointed T))
        (P : K0 T →+ BundleKSpec.Group ℂ D) (V : BundleKSpec.Group ℂ (pairSpace D h) →+ K0 T),
        restricts T e ∧ restricts D a ∧ Induced i p ∧ Induced j v ∧
        (∀ E, P (ofBundle E) = ofBundle (E.pullback (RelativeKSpec.inc D))) ∧
        (∀ E, V (ofBundle E) = ofBundle (E.pullback (collapse D h))) ∧
        (∀ z, a (p z) = P (e z)) ∧ ∀ z, e (v z) = V z.val

def relativeType : Prop := sequenceType.{u} ∧ GluingSpec.gluingType.{u}
end IndexGeometry.TOP05.RelativeSequence
