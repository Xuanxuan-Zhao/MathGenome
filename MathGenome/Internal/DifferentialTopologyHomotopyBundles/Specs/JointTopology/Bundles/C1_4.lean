import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing

noncomputable section
namespace JointTopology.Bundles.Transitions
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Frames FrameEquivalence
universe u
variable {X G P Q I J L : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I X} {V : Cover J X}
  {B : PrincipalBundle G X P}

structure Sections (U : Cover I X) (B : PrincipalBundle G X P) where
  s : ∀ i, C(U.U i,P)
  proj : ∀ i x, B.proj (s i x) = x.val

def Presents (S : Sections U B) (C : Cocycle U G) : Prop :=
  ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j),
    S.s j ⟨x,hj⟩ = B.action.act (S.s i ⟨x,hi⟩) (C.g i j ⟨x,hi,hj⟩)

abbrev Gauge (U : Cover I X) (G : Type u) [TopologicalSpace G] := ∀ i, C(U.U i,G)

def Change (C D : Cocycle U G) (a : Gauge U G) : Prop :=
  ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j),
    D.g i j ⟨x,hi,hj⟩ = (a i ⟨x,hi⟩)⁻¹ * C.g i j ⟨x,hi,hj⟩ * a j ⟨x,hj⟩

structure Refinement (W : Cover L X) (U : Cover I X) where
  idx : L → I
  sub : ∀ i, W.U i ⊆ U.U (idx i)

def restrict {W : Cover L X} (r : Refinement W U) (C : Cocycle U G) : Cocycle W G where
  g i j x := C.g (r.idx i) (r.idx j) ⟨x.val,r.sub i x.property.1,r.sub j x.property.2⟩
  one i x hi := C.one _ x (r.sub i hi)
  mul i j k x hi hj hk := C.mul _ _ _ x (r.sub i hi) (r.sub j hj) (r.sub k hk)
  continuous_g _ _ := (C.continuous_g _ _).comp (continuous_subtype_val.subtype_mk _)

def Related (C : Cocycle U G) (D : Cocycle V G) : Prop :=
  ∃ (L : Type u) (W : Cover L X) (r : Refinement W U) (t : Refinement W V)
    (a : Gauge W G), Change (restrict r C) (restrict t D) a

def principalStatement : Prop :=
  ∀ {X G : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  (∀ {I : Type u} {U : Cover I X} (C : Cocycle U G),
    ∃ (A : PrincipalObject G X) (S : Sections U A.bundle), Presents S C) ∧
  (∀ (A : PrincipalObject G X), ∃ (I : Type u) (U : Cover I X)
    (C : Cocycle U G) (S : Sections U A.bundle), Presents S C) ∧
  (∀ {I : Type u} {U : Cover I X} (A : PrincipalObject G X)
    (S : Sections U A.bundle) (C : Cocycle U G), Presents S C → ∀ a : Gauge U G,
    ∃ (T : Sections U A.bundle) (D : Cocycle U G),
      (∀ i x, T.s i x = A.bundle.action.act (S.s i x) (a i x)) ∧ Presents T D ∧ Change C D a) ∧
  ∀ {I J : Type u} {U : Cover I X} {V : Cover J X} (C : Cocycle U G) (D : Cocycle V G)
    (A F : PrincipalObject G X) (S : Sections U A.bundle) (T : Sections V F.bundle),
    Presents S C → Presents T D → (Nonempty (PrincipalIso A.bundle F.bundle) ↔ Related C D)

def VectorPresentation {K X I : Type} [RCLike K] [TopologicalSpace X] {n : ℕ}
    {U : Cover I X} (C : Cocycle U (GeneralLinear K n)) (E : VBundle K X) : Prop :=
  ∃ (A : PrincipalObject (GeneralLinear K n) X) (S : Sections U A.bundle),
    Nonempty (Link (MonoidHom.id _) A.bundle E none) ∧ Presents S C

def vectorStatement : Prop :=
  ∀ (K : Type) [RCLike K] {X : Type} [TopologicalSpace X],
  (∀ {n : ℕ} {I : Type} {U : Cover I X} (C : Cocycle U (GeneralLinear K n)),
    ∃ E : VBundle K X, E.rank = n ∧ VectorPresentation C E) ∧
  (∀ E : VBundle K X, ∃ (I : Type) (U : Cover I X) (C : Cocycle U (GeneralLinear K E.rank)),
    VectorPresentation C E) ∧
  ∀ {n : ℕ} {I J : Type} {U : Cover I X} {V : Cover J X}
    (C : Cocycle U (GeneralLinear K n)) (D : Cocycle V (GeneralLinear K n))
    (E F : VBundle K X), VectorPresentation C E → VectorPresentation D F →
    (Nonempty (E.Iso F) ↔ Related C D)

section Varying
open Operations (Part UnionTotal fiberAtRank insertVec)
variable {K X : Type} [RCLike K] [TopologicalSpace X]

/-- Each open cover is on a clopen rank stratum. Its index type can depend on n. -/
structure RankCocycle (K : Type) [RCLike K] {X : Type} [TopologicalSpace X]
    (r : X → ℕ) where
  index : ℕ → Type
  cover : ∀ n, Cover (index n) (Part r n)
  transitions : ∀ n, Cocycle (cover n) (GeneralLinear K n)

def RankPresentation (E : RankPieces K X) (C : RankCocycle K E.rank) : Prop :=
  ∀ n, VectorPresentation (C.transitions n) (E.piece n)

/-- A homeomorphism of coproducts acting by a linear equivalence over each x. -/
def UnionIso (E F : RankPieces K X) : Prop :=
  ∃ H : UnionTotal E ≃ₜ UnionTotal F, ∀ x,
    ∃ e : fiberAtRank E x ≃ₗ[K] fiberAtRank F x,
      ∀ v, H (insertVec E x v) = insertVec F x (e v)

def RankRelated {r s : X → ℕ} (C : RankCocycle K r) (D : RankCocycle K s) : Prop :=
  ∃ h : r = s, ∀ n, Related ((h ▸ C : RankCocycle K s).transitions n) (D.transitions n)

def varyingStatement : Prop :=
  ∀ (K : Type) [RCLike K] {X : Type} [TopologicalSpace X],
  (∀ (r : X → ℕ) (_hc : ∀ n, IsClopen {x | r x = n}) (C : RankCocycle K r),
    ∃ (E : RankPieces K X) (h : r = E.rank), RankPresentation E (h ▸ C)) ∧
  (∀ E : RankPieces K X, ∃ C : RankCocycle K E.rank, RankPresentation E C) ∧
  ∀ (E F : RankPieces K X) (C : RankCocycle K E.rank) (D : RankCocycle K F.rank),
    RankPresentation E C → RankPresentation F D → (UnionIso E F ↔ RankRelated C D)
end Varying

end JointTopology.Bundles.Transitions
