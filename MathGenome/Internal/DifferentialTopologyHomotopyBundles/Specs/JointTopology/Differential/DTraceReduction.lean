import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceCompare

noncomputable section
namespace JointTopology.TraceCompare
open HandleData SmoothManifolds Set Filter Topology Function
universe u v
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

namespace Resolution
open AttachTransport
variable {P : Pushout W Y a} (R : Rounding P)

def sharp : Rim k q × angle R.radius → Y.X :=
  R.chart ∘ (Homeomorph.refl (Rim k q)).prodCongr R.change

def coord (H : Plane → Plane) {r : ℝ} (p : Rim k q × angle r) :=
  (p.1.1.val,p.1.2.val,H p.2.val)

def tests (H : Plane → Plane) : Plots Y.X := fun D f x =>
  ContinuousAt f x ∧
    (f x ∉ range (sharp R) → charts Y.smooth D f x) ∧
    ∀ g : D → Rim k q × angle R.radius, ContinuousAt g x →
      sharp R ∘ g =ᶠ[𝓝 x] f → ambient (coord H) D g x

def tube (δ : ℝ) : Set Y.X :=
  sharp R '' {p | p.2.val ∈ square δ}


structure Pieces (W : Body.{u} n) (a : Wall k q → W.X) where
  base : W.X ≃ₜ W.X
  handle : Change k q
  smooth : ∀ x, matchesAt (charts W.smooth) (charts W.smooth) base x
  foot : ∀ p, base (a p) = a (handle.foot p)

variable (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a)

def Lifts (e : Y.X ≃ₜ Z.X) : Prop :=
  (∀ x, e (S.old x) = U.old (A.base x)) ∧
  (∀ p, e (S.block p) = U.block (A.handle.block p))

/-- Agreement of the two summand maps with product coordinates at the rim.
The inputs can have different chart radii. -/
def FitsRim (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a) (δ : ℝ) : Prop :=
  δ < S.rounding.radius ∧ δ < U.rounding.radius ∧
  (∀ z p (hp : p ∈ leftHalf S.rounding.radius) (ht : p ∈ leftHalf U.rounding.radius),
    p ∈ square δ → A.base (S.rounding.left (z,⟨p,hp⟩)) = U.rounding.left (z,⟨p,ht⟩)) ∧
  (∀ z p (hp : p ∈ quadrant S.rounding.radius) (ht : p ∈ quadrant U.rounding.radius),
    p ∈ square δ → A.handle.block (S.rounding.right (z,⟨p,hp⟩)) =
      U.rounding.right (z,⟨p,ht⟩))

def Splices (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a)
    (z : Wall k q) : Prop :=
  ∀ m (D : Set (ModelData.Euclidean m)) (x : D) (f : D → Y.X) (g : D → Z.X),
    f x = S.old (a z) →
    (∀ y w, f y = S.old w → g y = U.old (A.base w)) →
    (∀ y p, f y = S.block p → g y = U.block (A.handle.block p)) →
    (tests S.rounding id D f x ↔ tests U.rounding id D g x)

def remaining (δ : ℝ) : Set (Wall k q) :=
  {z | S.old (a z) ∉ tube S.rounding δ}

namespace RimCollar
abbrev Base (k q : ℕ) (r : ℝ) := Rim k q × Ico (0 : ℝ) r

def plots (k q : ℕ) (r : ℝ) : Plots (Base k q r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

variable {r : ℝ}

theorem line_mem (s : Ico (0:ℝ) r) : ((0,s.val) : Plane) ∈ square r :=
  ⟨by change |(0:ℝ)| < r; rw [abs_zero]; exact s.property.1.trans_lt s.property.2,
    by change |s.val| < r; rw [abs_of_nonneg s.property.1]; exact s.property.2⟩

def pos (p : Base k q r) : Rim k q × leftHalf r :=
  (p.1,⟨(0,p.2.val),line_mem p.2,le_rfl⟩)

def neg (p : Base k q r) : Rim k q × quadrant r :=
  (p.1,⟨(0,p.2.val),line_mem p.2,le_rfl,p.2.property.1⟩)

theorem exists_foot (p : Base k q S.rounding.radius) :
    ∃ z : Wall k q, a z = S.rounding.left (pos p) ∧ wall z = S.rounding.right (neg p) :=
  (S.meet _ _).mp ((S.rounding.oldChart (pos p)).trans (S.rounding.blockChart (neg p)).symm)

def foot (p : Base k q S.rounding.radius) := (exists_foot S p).choose

end RimCollar
/-- A local correction can be repeated after previous corrections. It must keep
the specified smaller product at the rim and all previously smooth wall germs. -/
def Corrects (μ : Wall k q ≃ₜ Wall k q) (B : Set W.X) (β : ℝ) (K : Set (Wall k q)) : Prop :=
  ∀ A : Pieces W a, A.handle.foot = μ → A.base '' B = B → FitsRim S U A β →
    ∃ A' : Pieces W a, A'.handle.foot = μ ∧ A'.base '' B = B ∧ FitsRim S U A' β ∧
      ∀ z, z ∈ K ∨ Splices S U A z → Splices S U A' z

def unchanged (W : Body.{u} n) (a : Wall k q → W.X) : Pieces W a where
  base := Homeomorph.refl _
  handle := {
    block := Homeomorph.refl _
    foot := Homeomorph.refl _
    blockSmooth := fun _ _ _ _ _ _ => Iff.rfl
    footSmooth := fun _ _ _ _ _ _ => Iff.rfl
    onWall := fun _ => rfl
    onFree := fun _ => Iff.rfl }
  smooth := fun _ _ _ _ _ _ => Iff.rfl
  foot := fun _ => rfl

end Resolution
open Resolution Resolution.RimCollar

def compareBirthType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} [CompactSpace W.X] (B : Set W.X) (hk : k = 0)
    (S : Attachment W Y a) (T : Attachment W Z a),
    ∃ e : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth e ∧
      e '' (S.old '' B) = T.old '' B

def cap_fitType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a) (hq : q = 0),
    ∃ δ > 0, FitsRim S U (unchanged W a) δ

def compare_localType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a) [CompactSpace W.X] {B : Set W.X}
    (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a))
    (A : Pieces W a) (mark : A.base '' B = B) {δ β : ℝ} (hb : 0 < β) (hd : β < δ)
    (fit : FitsRim S U A δ)
    (corr : ∀ z ∈ remaining S δ, ∃ V ∈ 𝓝 z, Corrects S U A.handle.foot B β V),
    ∃ d : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth d ∧
      d '' (S.old '' B) = U.old '' B

def sharp_productType : Prop :=
  ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {P : Pushout W Y a} (R : Rounding P),
    openProduct (seamPlots k q (angle R.radius)) (tests R id) (sharp R)

def lift_piecesType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a), ∃ e, Lifts S U A e

def remaining_iffType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} {U : Attachment W Z a} {A : Pieces W a} {S : Attachment W Y a} {δ : ℝ}
    (fit : FitsRim S U A δ) (z : Wall k q),
    A.handle.foot z ∈ remaining U δ ↔ z ∈ remaining S δ

def splices_iffType : Prop :=
  ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a) {A : Pieces W a} {e : Y.X ≃ₜ Z.X} (h : Lifts S U A e)
    (z : Wall k q),
    Splices S U A z ↔ matchesAt (tests S.rounding id) (tests U.rounding id) e (S.old (a z))

def foot_leftType : Prop :=
  ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (p : Base k q S.rounding.radius),
    a (foot S p) = S.rounding.left (pos p)

def foot_rightType : Prop :=
  ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a) (p : Base k q S.rounding.radius),
    wall (foot S p) = S.rounding.right (neg p)

def foot_productType : Prop :=
  ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} (S : Attachment W Y a),
    openProduct (plots k q S.rounding.radius) (wallPlots k q) (foot S)

end JointTopology.TraceCompare
