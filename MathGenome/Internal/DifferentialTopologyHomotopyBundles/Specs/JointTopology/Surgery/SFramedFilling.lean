import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedExpansion

noncomputable section
namespace JointTopology.FramedFilling
open HandleData SurgeryData Crossing FirstChart FramedPolar FramedExpansion Radial RimData Set Filter Topology
open CancelData (Point Width Radius Y H Q B firstRegion secondRegion)
open scoped ContDiff
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d} {f : Framing L k (q+1)}

def normals₂ (r : DRound.Rounding) (w : Width) (δ : Radius) (p : Point k q) : Plane :=
  (H r w p,Q δ p)

def rimType : Prop :=
  ∀ {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (w : Width) (δ : Radius),
    w.val < 1/4 → ∀ p : Point k q, Y p ≤ 3 → H r w p = 0 → ‖p.2.2‖ < 1/3 →
    (∃ t : ℝ → ℝ, t 0 = 1 ∧ ContDiffAt ℝ ∞ t 0 ∧
      ∀ᶠ a in 𝓝 (0:ℝ), level r w p.2.2 (ray (p.1,p.2.1-1) (t a)) = a) ∧
    (Q δ p = 0 → Function.Surjective (fderiv ℝ (normals₂ r w δ) p))

def roundType : Prop :=
  ∀ {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (w w' : Width) (δ : Radius),
    w'.val < δ.val^2/4 →
    ContDiff ℝ ∞ (fun p : Point k q => CancelData.M r w' (H r w p) (Q δ p)) ∧
    ∀ p : Point k q,
    (3 < Y p → (p ∈ secondRegion r w w' δ ↔ p ∈ firstRegion r w)) ∧
    (Y p ≤ 3 →
      (p ∈ secondRegion r w w' δ ↔ 0 ≤ CancelData.M r w' (H r w p) (Q δ p)) ∧
      let filled := p ∈ firstRegion r w ∨ (‖p.2.2‖ ≤ δ.val ∧ (p.1,p.2.1) ∈ B r w p.2.2)
      (filled → p ∈ secondRegion r w w' δ) ∧
      (normals₂ r w δ p ∉ square (2*w'.val) → (p ∈ secondRegion r w w' δ ↔ filled)))

structure Balls (k q : ℕ) [NeZero k] [NeZero q] (r : DRound.Rounding) (w : Width) where
  toBall : V q → V (k+1) → Space k
  inv : V q → Space k → V (k+1)
  forward : ∀ z, ‖z‖ < 1/3 → ∀ v, ‖v‖ ≤ 1 → toBall z v ∈ B r w z ∧
    inv z (toBall z v) = v ∧ ContDiffAt ℝ ∞ (Function.uncurry toBall) (z,v) ∧
    (‖v‖ = 1 ↔ toBall z v ∈ frontier (B r w z))
  backward : ∀ z, ‖z‖ < 1/3 → ∀ x ∈ B r w z, ‖inv z x‖ ≤ 1 ∧ toBall z (inv z x) = x ∧
    ContDiffAt ℝ ∞ (Function.uncurry inv) (z,x)

variable {r : DRound.Rounding} {w : Width}
def edge (T : Balls k q r w) (ρ : ℝ) (p : Wall (k+1) q) :=
  T.toBall (ρ • p.2.val) p.1.val

def band (T : Balls k q r w) (ρ : ℝ) : Set (Wall (k+1) q) :=
  {p | ‖p.2.val‖ < 1 ∧ w.val < longitude (ρ • p.2.val) (edge T ρ p)}

def flat (T : Balls k q r w) (ρ : ℝ) (p : band T ρ) :=
  ((edge T ρ p.val).1,ρ • p.val.2.val)

def oldChart (J : Replacement f M) (N : Framing M (k+1) q) (T : Balls k q r w) (ρ : ℝ) : Prop :=
  IsOpen (band T ρ) ∧ IsOpenEmbedding (flat T ρ) ∧
  range (flat T ρ) = {p | ‖p.2‖ < ρ ∧ ‖p.1‖^2 < 3 ∧ w.val < longitude p.2 (p.1,0)} ∧
  ∃ i : band T ρ → complement f,
    (∀ p, J.keep (i p) = N.a p.val ∧ (i p).val ∉ range f.a ∧ (edge T ρ p.val).2 = 0) ∧
    openProduct (ambient (flat T ρ)) (charts L.smooth) (Subtype.val ∘ i)

def relative (F N : Framing M (k+1) q) : Prop :=
  ∀ {A P : Closed.{u} d} {C : Cobordism A M} {D : Cobordism A P},
    ∀ c : Collared C, ∀ S : Step C.outgoing D.outgoing F,
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∃ (R : Closed.{u} d) (E : Cobordism A R) (U : Step C.outgoing E.outgoing N)
      (G : D.W.X → E.W.X) (g : P.X → R.X),
      U.glue.old ∘ C.incoming.map = E.incoming.map ∧
      IsDiffeomorphism D.W.smooth E.W.smooth G ∧ IsDiffeomorphism P.smooth R.smooth g ∧
      G ∘ D.outgoing.map = E.outgoing.map ∘ g ∧ G ∘ S.glue.block = U.glue.block ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (S.glue.old (c.left.j (x,s))) =
        U.glue.old (c.left.j (x,s))

/-- ρ is the margin radius. The chart covers every closed label disk δ < ρ.
The second chart formula uses the very same j on both sides of the cut. -/
def fillingType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d} {f : Framing L k (q+1)}
    (J : Replacement f M) (F : Framing M (k+1) q) (e : Coordinates k)
    (C : Axes q) (ρ h : ℝ), Chart e → 0 < ρ → ρ < 1/4 → 0 < h → 2*h < 1 →
    Central J F e C ρ h →
    ∃ (b : ℝ) (hb : 1 < b) (j : Wide (q+1) k b → M.X) (c : ℝ),
    Full M j ∧ (∀ p, j (includeWall hb p) = J.insert p) ∧ 0 < c ∧
    ∀ (r : DRound.Rounding) (w : Width) (σ : ℝ), w.val < σ → σ < 1/4 → σ < c →
    ∃ (T : Balls k q r w) (N : Framing M (k+1) q) (D : V (q+1) → ℝ) (a m : ℝ),
      relative F N ∧ oldChart J N T ρ ∧ ContDiff ℝ ∞ D ∧ (∀ y, 1 < D y) ∧
      0 < a ∧ a < m ∧ m < 2*h ∧
      (∀ z : Disk q, ∀ x : V k, ‖x‖ ≤ m →
        let Z := ρ • z.val
        let p := (e.symm x,z)
        ∃ v : Wide (q+1) k b, N.a p = j v ∧ ‖v.2.val‖ < b ∧
          C.split v.1.val = (-Real.sqrt (1-‖Z‖^2),Z) ∧
          D v.1.val = 3 - Real.sqrt (1-‖Z‖^2) ∧
          (∃ t : ℝ, 0 < t ∧ v.2.val = t • x ∧ ∃ s : ℝ, 0 < s ∧ (edge T ρ p).1 = s • x) ∧
          long D v.1 v.2.val = longitude Z (edge T ρ p) ∧
          (‖x‖ = a → longitude Z (edge T ρ p) = σ)) ∧
      (∀ p : Wall (k+1) q,
        (longitude (ρ • p.2.val) (edge T ρ p) ≤ σ ↔ ∃ x, ‖x‖ ≤ a ∧ p.1 = e.symm x) ∧
        (σ < longitude (ρ • p.2.val) (edge T ρ p) →
          N.a p ∈ range J.keep ∧ ∀ v, N.a p = j v → σ < long D v.1 v.2.val)) ∧
      ∀ δ : Radius, δ.val < ρ → ∃ U : Framing M (k+1) q, SameTrace N U ∧
        ∀ p : Wall (k+1) q, ∃ z : Disk q, ‖z.val‖ < 1 ∧ ρ • z.val = δ.val • p.2.val ∧ U.a p = N.a (p.1,z)

end JointTopology.FramedFilling
