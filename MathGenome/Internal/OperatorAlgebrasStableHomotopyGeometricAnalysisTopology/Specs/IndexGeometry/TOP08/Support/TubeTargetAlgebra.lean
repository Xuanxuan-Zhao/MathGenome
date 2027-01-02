import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget.Scalars
open SimpleMaps DeckSpec SmoothPDSpec
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {G H : Type} [Group G] [Group H] (φ : G ≃* H)
  {n m : ℕ} {C D U : Chains G}

abbrev coeff := MonoidAlgebra.mapDomainRingEquiv ℤ φ

def row (n : ℕ) : (Fin n → RingOf G) ≃+ (Fin n → RingOf H) where
  toFun x i := coeff φ (x i)
  invFun y i := (coeff φ).symm (y i)
  left_inv _ := funext fun _ => RingEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => RingEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma row_mul (a : RingOf G) (x : Fin n → RingOf G) :
    row φ n (a • x) = coeff φ a • row φ n x :=
  funext fun i => map_mul (coeff φ) a (x i)

lemma row_single (j : Fin n) :
    row φ n (Pi.single j 1) = Pi.single j 1 := by
  funext k
  change coeff φ ((Pi.single j 1 : Fin n → RingOf G) k) = _
  by_cases h : k = j
  · subst k; rw [Pi.single_eq_same,Pi.single_eq_same,map_one]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

def matrix (a : (Fin n → RingOf G) →ₗ[RingOf G] (Fin m → RingOf G)) :
    (Fin n → RingOf H) →ₗ[RingOf H] (Fin m → RingOf H) where
  toFun x := row φ m (a ((row φ n).symm x))
  map_add' := by intros; simp only [map_add]
  map_smul' r x := by
    obtain ⟨t,rfl⟩ := (coeff φ).surjective r
    obtain ⟨z,rfl⟩ := (row φ n).surjective x
    simp only [RingHom.id_apply,← row_mul,AddEquiv.symm_apply_apply,map_smul]


lemma apply_row (a : (Fin n → RingOf G) →ₗ[RingOf G] (Fin m → RingOf G))
    (x : Fin n → RingOf G) : matrix φ a (row φ n x) = row φ m (a x) := by
  change row φ m (a ((row φ n).symm (row φ n x))) = _
  rw [AddEquiv.symm_apply_apply]

def chains (C : Chains G) : Chains H where
  r := C.r
  bounded := C.bounded
  d i := matrix φ (C.d i)
  dd i x := by
    obtain ⟨y,rfl⟩ := (row φ _).surjective x
    rw [apply_row,apply_row,C.dd,map_zero]

end IndexGeometry.TOP08.TubeTarget.Scalars

namespace IndexGeometry.TOP08.TubeTarget.Cap
section

open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec DualCells SimpleMaps
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
  {b : X} {c : Y} {A B : Subcomplex X} {T U : Subcomplex Y}
  {C D : Chains (Pi1 X b)} {M N : Chains (Pi1 Y c)}
  {n p q : ℕ}

abbrev post (f : C(X,Y)) (s : S X n) : S Y n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk n)) s

def pad {α β : Type} [Zero β] (f : α → β) : Option α → β
  | none => 0
  | some j => f j

/-- Coordinate test for extending a cellular comparison on the old lifted cells.
The new rows indexed by none must vanish on chains from the old cover. -/
def extendsRead (j : C(IdSpace b,IdSpace c)) (ρ : RingOf (Pi1 X b) →+* RingOf (Pi1 Y c))
    (P : Model A b C) (P' : Model T c M) (u : ∀ k : ℕ, Fin (M.r k) → Option (Fin (C.r k))) :=
  ∀ (k : ℕ) (s : S (IdSpace b) k) a,
    P'.read k (Finsupp.single (post j s) 1) a =
      ρ (pad (P.read k (Finsupp.single s 1)) (u k a))

end
open SimpleMaps DeckSpec SmoothPDSpec
open scoped Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {C D M N U : Chains G} {n : ℕ}

/-- A simple inclusion with the indicated old coordinates. -/
def embeds (C M : Chains G) (u : ∀ k : ℕ, Fin (M.r k) → Option (Fin (C.r k))) :=
  ∃ a : Map C M, torsion a 0 ∧ ∀ (k : ℕ) x j, a.app k x j = pad x (u k j)

open P202.Cellular P202Specs.Topology JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec DualCells
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
  {b : X} {c : Y} {A B : Subcomplex X} {T R : Subcomplex Y}
  {L K Z : Chains (Pi1 X b)} {P : Model A b L} {Q : Model B b K}

structure Enlargement (j : C(IdSpace b,IdSpace c)) (φ : Pi1 X b ≃* Pi1 Y c)
    (P : Model A b L) (T : Subcomplex Y) where
  target : Chains (Pi1 Y c)
  model : Model T c target
  old : ∀ k : ℕ, Fin (target.r k) → Option (Fin (L.r k))
  simple : embeds (Scalars.chains φ L) target old
  read : extendsRead j (Scalars.coeff φ).toRingHom P model old

def TransportMatrix : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {b : X} {c : Y} {A B : Subcomplex X} {T R : Subcomplex Y}
    {L K Z : Chains (Pi1 X b)} {P : Model A b L} {Q : Model B b K} {n : ℕ}
    {j : C(IdSpace b,IdSpace c)} {φ : Pi1 X b ≃* Pi1 Y c}
    (l : Enlargement j φ P T) (r : Enlargement j φ Q R)
    {w : ZChain (IdSpace b) n} {E : Dual n L Z} {f : Map Z K}
    (_ : capMatrix false P Q w E f) (_ : torsion f 0),
    ∃ (V : Chains (Pi1 Y c)) (F : Dual n l.target V) (g : Map V r.target),
      capMatrix false l.model r.model (push j n w) F g ∧ torsion g 0
end IndexGeometry.TOP08.TubeTarget.Cap
