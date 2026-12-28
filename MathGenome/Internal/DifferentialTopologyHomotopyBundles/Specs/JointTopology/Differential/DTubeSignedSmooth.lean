import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery
noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set Filter Topology
universe u
section Rechart
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {J : Pushout W Y a}

def sharp (R : Rounding J) (x : Rim k q × angle R.radius) : Y.X :=
  R.chart (x.1,R.change x.2)

end Rechart
namespace Sharp
variable {n k q m : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a} {K : Pushout W Z a}
  (R : Rounding J) (T : Rounding K)

abbrev Patch (k q : ℕ) (r : ℝ) := Rim k q × angle r

def coord {r : ℝ} (H : Plane → Plane) (p : Patch k q r) :=
  (p.1.1.val,p.1.2.val,H p.2.val)

def tests (H : Plane → Plane) : Plots Y.X := fun s f x =>
  ContinuousAt f x ∧
    (f x ∉ range (sharp R) → charts Y.smooth s f x) ∧
    ∀ g : s → Patch k q R.radius, sharp R ∘ g =ᶠ[𝓝 x] f →
      ambient (coord H) s g x

def Aligned (F : Y.X ≃ₜ Z.X) (t : ℝ) : Prop :=
  ∀ (p : Patch k q R.radius) (b : Patch k q T.radius),
    p.2.val ∈ square t → p.1 = b.1 → p.2.val = b.2.val →
    F (sharp R p) = sharp T b

end Sharp

def sharpType := ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a} (R : Rounding J), Rim k q × angle R.radius → Y.X
def sharpValue : sharpType := @sharp
namespace Sharp
def PatchType := ℕ → ℕ → ℝ → Type
def PatchValue : PatchType := Patch
def coordType := ∀ {k q : ℕ} {r : ℝ}, (Plane → Plane) → Patch k q r → V k × V q × Plane
def coordValue : coordType := @coord
def testsType := ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a}, Rounding J → (Plane → Plane) → Plots Y.X
def testsValue : testsType := @tests
def AlignedType := ∀ {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a} {K : Pushout W Z a}, Rounding J → Rounding K → (Y.X ≃ₜ Z.X) → ℝ → Prop
def AlignedValue : AlignedType := @Aligned
end Sharp

def smoothSignedWallType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a : Framing M 1 d} (S : Step D.outgoing E.outgoing a)
    (B : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    B.glue.old ∘ D.incoming.map = C.incoming.map →
    let P := S.glue
    let Q := B.glue
    let b := D.outgoing.map ∘ a.a
    ∀ (φ : Wall 1 d ≃ₜ Wall 1 d) (l : D.W.X ≃ₜ D.W.X) (r : Handle 1 d ≃ₜ Handle 1 d),
    (∀ z, matchesAt (wallPlots 1 d) (wallPlots 1 d) φ z) →
    (∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) l x) →
    (∀ x, matchesAt (handlePlots 1 d) (handlePlots 1 d) r x) →
    (∀ z, l (b z) = b (φ z)) → (∀ z, r (wall z) = wall (φ z)) →
    (∃ U : Set D.W.X, IsOpen U ∧ range D.incoming.map ⊆ U ∧ EqOn l id U) →
    ∀ t : ℝ, 0 < t → t ≤ min P.rounding.radius Q.rounding.radius →
    (∀ z (p : leftHalf P.rounding.radius) (v : leftHalf Q.rounding.radius),
      p.val ∈ square t → p.val = v.val → l (P.rounding.left (z,p)) = Q.rounding.left (z,v)) →
    (∀ z (p : quadrant P.rounding.radius) (v : quadrant Q.rounding.radius),
      p.val ∈ square t → p.val = v.val → r (P.rounding.right (z,p)) = Q.rounding.right (z,v)) →
    ∀ F : E.W.X ≃ₜ C.W.X, F ∘ P.old = Q.old ∘ l → F ∘ P.block = Q.block ∘ r →
    ∃ (G : E.W.X ≃ₜ C.W.X) (s : ℝ), 0 < s ∧ s ≤ t ∧
      (∀ y, matchesAt (Sharp.tests P.rounding id) (Sharp.tests Q.rounding id) G y) ∧
      Sharp.Aligned P.rounding Q.rounding G s ∧
      ∃ U : Set D.W.X, IsOpen U ∧ range D.incoming.map ⊆ U ∧ EqOn (G ∘ P.old) Q.old U

end JointTopology.BallTube
