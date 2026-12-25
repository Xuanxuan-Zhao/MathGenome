import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry

noncomputable section

open scoped unitInterval
open Set CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open P202Specs.GoodPairQuotient

universe u

namespace JointGeometry.RelativeExcision.ConeTriad.Specs

/-- An actual strong deformation retraction onto an ambient subspace. -/
structure Deformation {T : BasedSpace.{u}} (V S : Set T) where
  subset : S ⊆ V
  homotopy : C(I × V, V)
  zero : ∀ x, homotopy (0, x) = x
  terminal : ∀ x, (homotopy (1, x)).val ∈ S
  fixed : ∀ t x, x.val ∈ S → homotopy (t, x) = x

def subBased (T : BasedSpace.{u}) (S : Set T) (h : T.point ∈ S) : BasedSpace.{u} :=
  based S ⟨T.point, h⟩

def subsetMap {T : BasedSpace.{u}} {S V : Set T} {hS : T.point ∈ S}
    {hV : T.point ∈ V} (h : S ⊆ V) : BasedMap (subBased T S hS) (subBased T V hV) :=
  ⟨⟨Set.inclusion h, continuous_inclusion h⟩, rfl⟩

/-- The comparison uses the inclusions of subspaces, with both squares commuting
as based maps. The three homotopies fix their original subspaces pointwise. -/
def OpenComparison {T : BasedSpace.{u}} (L R N M : Set T) (hp : T.point ∈ L ∩ R)
    (hN : L ∩ R ⊆ N) (hM : L ∩ R ⊆ M) : Prop :=
  let U := L ∪ M
  let V := R ∪ N
  have hU : T.point ∈ U := Or.inl hp.1
  have hV : T.point ∈ V := Or.inl hp.2
  have hUV : T.point ∈ U ∩ V := ⟨hU, hV⟩
  IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
    Nonempty (Deformation U L) ∧ Nonempty (Deformation V R) ∧
    Nonempty (Deformation (U ∩ V) (L ∩ R)) ∧
    ((subsetMap (hS := hp.1) (hV := hU) subset_union_left).comp
      (subsetMap (hS := hp) (hV := hp.1) inter_subset_left) =
      (subsetMap (hS := hUV) (hV := hU) inter_subset_left).comp
        (subsetMap (hS := hp) (hV := hUV)
          (fun _ hx => ⟨Or.inr (hM hx), Or.inr (hN hx)⟩))) ∧
    ((subsetMap (hS := hp.2) (hV := hV) subset_union_left).comp
      (subsetMap (hS := hp) (hV := hp.2) inter_subset_right) =
      (subsetMap (hS := hUV) (hV := hV) inter_subset_right).comp
        (subsetMap (hS := hp) (hV := hUV)
          (fun _ hx => ⟨Or.inr (hM hx), Or.inr (hN hx)⟩)))

/-- Open in the subspace topology of the specified arm. -/
def OpenIn {T : BasedSpace.{u}} (L N : Set T) : Prop :=
  N ⊆ L ∧ IsOpen ((Subtype.val : L → T) ⁻¹' N)

def openComparison : Prop :=
  ∀ {T : BasedSpace.{u}} {L R N M : Set T} (hp : T.point ∈ L ∩ R)
    (_hL : IsClosed L) (_hR : IsClosed R) (_cover : L ∪ R = univ)
    (_hN : OpenIn L N) (_hM : OpenIn R M)
    (dN : Deformation N (L ∩ R)) (dM : Deformation M (L ∩ R)),
    OpenComparison L R N M hp dN.subset dM.subset

def coneToSuspension (A : BasedSpace.{u}) : BasedMap (reducedCone A) (suspension A) where
  hom := ⟨Quotient.lift (fun p : I × A => suspMk A (unitInterval.symm p.1) p.2) (by
    intro p q h
    rcases h with rfl | ⟨hp,hq⟩
    · rfl
    · have collapse (z : I × A) (hz : z.1 = 0 ∨ z.2 = A.point) :
          suspMk A (unitInterval.symm z.1) z.2 = (suspension A).point := by
        rcases hz with ht | ha
        · rw [ht, unitInterval.symm_zero]
          exact suspMk_eq_point (Or.inr (Or.inl rfl))
        · exact suspMk_eq_point (Or.inr (Or.inr ha))
      exact (collapse p hp).trans (collapse q hq).symm),
    continuous_quot_lift _ ((continuous_suspMk A).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  point_eq := suspMk_eq_point (Or.inr (Or.inl unitInterval.symm_zero))

/-- The attached cone uses the reversed coordinate since the mapping-cone
model puts the attaching face at zero. -/
def includeAttachedCone {A X : BasedSpace.{u}} (f : BasedMap A X) :
    BasedMap (reducedCone A) (mappingCone f) where
  hom := ⟨Quotient.lift (fun p : I × A =>
      coneCylinder f (unitInterval.symm p.1, p.2)) (by
      intro p q h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · have eq (z : I × A) (hz : z.1 = 0 ∨ z.2 = A.point) :
            coneCylinder f (unitInterval.symm z.1, z.2) =
              (mappingCone f).point := by
          rcases hz with ht | ha
          · rw [ht, unitInterval.symm_zero, coneCylinder_one]
          · rw [ha, coneCylinder_point]
        exact (eq p hp).trans (eq q hq).symm),
    continuous_quot_lift _ ((coneCylinder f).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  point_eq := by
    change coneCylinder f (unitInterval.symm 0, A.point) = _
    exact coneCylinder_point f _


def attachedConeGeometry : Prop :=
  ∀ {A X : BasedSpace.{u}} [T1Space A] (f : BasedMap A X)
    (_hf : Topology.IsClosedEmbedding f),
    Topology.IsClosedEmbedding (coneInclusion f) ∧
    Topology.IsClosedEmbedding (includeAttachedCone f) ∧
    (coneInclusion f).comp f = (includeAttachedCone f).comp (coneBase A) ∧
    range (coneInclusion f) ∪ range (includeAttachedCone f) = univ ∧
    range (coneInclusion f) ∩ range (includeAttachedCone f) = range ((coneInclusion f).comp f)

def attachedConePushout : Prop :=
  ∀ {A X Y : BasedSpace.{u}} (f : BasedMap A X)
    (g : BasedMap X Y) (k : BasedMap (reducedCone A) Y)
    (_ : g.comp f = k.comp (coneBase A)),
    ∃! F : BasedMap (mappingCone f) Y,
      F.comp (coneInclusion f) = g ∧ F.comp (includeAttachedCone f) = k

/-- The designated neighborhoods in the two arms give the open diagram. -/
def AttachedOpenComparison {A X : BasedSpace.{u}} (f : BasedMap A X)
    (D E : Data.{u}) (hD : D.pair.space = X.space)
    (hE : E.pair.space = (reducedCone A).space) : Prop :=
  let L := range (coneInclusion f)
  let R := range (includeAttachedCone f)
  let N := coneInclusion f '' (hD ▸ D.neighborhood : Set X)
  let M := includeAttachedCone f '' (hE ▸ E.neighborhood : Set (reducedCone A))
  ∃ (hp : (mappingCone f).point ∈ L ∩ R) (hN : L ∩ R ⊆ N) (hM : L ∩ R ⊆ M),
    OpenComparison L R N M hp hN hM

def mappingConeComparison : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X),
    ∃ (D E : Data.{u}) (hD : D.pair = pair A) (hE : E.pair = conePair (subspace A)),
      AttachedOpenComparison (inclusion A) D E
        (congrArg (fun P : JointGeometry.Homology.Specs.Pair => P.space) hD)
        (congrArg (fun P : JointGeometry.Homology.Specs.Pair => P.space) hE)

def doubleConeComparison : Prop :=
  ∀ (X : BasedCW.{u}),
    ∃ (D : Data.{u}) (hD : D.pair = conePair X.toBasedSpace),
      AttachedOpenComparison (coneBase X.toBasedSpace) D D
        (congrArg (fun P : JointGeometry.Homology.Specs.Pair => P.space) hD)
        (congrArg (fun P : JointGeometry.Homology.Specs.Pair => P.space) hD)

def doubleConePair (A : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨(mappingCone (coneBase A)).space, range (includeAttachedCone (coneBase A))⟩

/-- The first relative pair includes into the union relative to the second cone. -/
def doubleConePairMap (A : BasedSpace.{u}) : conePair A ⟶ doubleConePair A :=
  ⟨TopCat.ofHom (coneInclusion (coneBase A)).hom, by
    rintro _ ⟨a, rfl⟩
    refine ⟨coneBase A a, ?_⟩
    change coneCylinder (coneBase A) (unitInterval.symm 1, a) = _
    rw [unitInterval.symm_one, coneCylinder_zero]
    rfl⟩

def doubleConeQuotient : Prop :=
  ∀ A : BasedSpace.{u},
    ∃ (e : quotientSpace (doubleConePair A) ≃ₜ suspension A)
      (reverse : suspension A ≃ₜ suspension A),
      reverse (suspension A).point = (suspension A).point ∧
      (∀ t a, reverse (suspMk A t a) = suspMk A (unitInterval.symm t) a) ∧
      e (quotientProjection (doubleConePair A) (mappingCone (coneBase A)).point) =
        (suspension A).point ∧
      ∀ x : reducedCone A,
        reverse (e (Foundations.quotientMapOfPair (doubleConePairMap A)
          (quotientProjection (conePair A) x))) = coneToSuspension A x

end JointGeometry.RelativeExcision.ConeTriad.Specs
