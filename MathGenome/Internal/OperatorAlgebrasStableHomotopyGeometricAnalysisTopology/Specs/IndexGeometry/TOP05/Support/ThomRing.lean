import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLevels
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ThomRingSpec
open ThomLevels

variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N}

def sum {r s t u : ℕ} (e : Fin r ≃ Fin t) (f : Fin s ≃ Fin u) :
    Fin (r+s) ≃ Fin (t+u) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

/-- Commutative symmetric ring spectrum in the coordinate sphere S^K.
In the symmetric sequence presentation the structure operations are left
multiplication by the sphere monoid via η. Reindexing acts on sphere
vectors by relabelling their coordinates. -/
structure Ring (A : Tower K T ev) where
  act : ∀ {r s}, (Fin r ≃ Fin s) → BasedMap (A.level r) (A.level s)
  id : ∀ r x, act (Equiv.refl (Fin r)) x = x
  comp : ∀ {r s t} (e : Fin r ≃ Fin s) (f : Fin s ≃ Fin t) x,
    act (e.trans f) x = act f (act e x)
  mul : ∀ r s, A.level r → A.level s → A.level (r+s)
  cont : ∀ r s, Continuous (X := Spaces.product (A.level r) (A.level s))
    (fun p => mul r s p.1 p.2)
  left : ∀ r s y, mul r s (A.pt r) y = A.pt (r+s)
  right : ∀ r s x, mul r s x (A.pt s) = A.pt (r+s)
  natural : ∀ {r s t u} (e : Fin r ≃ Fin t) (f : Fin s ≃ Fin u) x y,
    act (sum e f) (mul r s x y) = mul t u (act e x) (act f y)
  assoc : ∀ r s t x y z, act (finCongr (Nat.add_assoc r s t)) (mul (r+s) t (mul r s x y) z) =
    mul r (s+t) x (mul s t y z)
  symm : ∀ r s x y, act finAddFlip (mul r s x y) = mul s r y x
  η : ∀ r, BasedMap (compactify (Std K r)) (A.level r)
  equivariant : ∀ {r s} (e : Fin r ≃ Fin s) (v : Std K r),
    act e (η r (OnePoint.some v)) = η s (OnePoint.some (v ∘ e.symm))
  add : ∀ r s (v : Std K r) (w : Std K s),
    mul r s (η r (OnePoint.some v)) (η s (OnePoint.some w)) =
      η (r+s) (OnePoint.some (Fin.append v w))
  one : ∀ r x, act (finCongr (Nat.zero_add r))
    (mul 0 r (η 0 (OnePoint.some 0)) x) = x
  standard : ∀ r, ∃ a : Frame K r r, (∀ v (j : Fin r), a.eval v j.val = v j) ∧
    ∀ v, η r (OnePoint.some v) = A.rep a v
  product : ∀ r s N M, ∃ (L : ℕ) (i : Fin (N+M) ↪ Fin L),
    ∀ (a : Frame K r N) (b : Frame K s M), ∃ c : Frame K (r+s) L, joined i a b c ∧
      ∀ v w, mul r s (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w)

def shift {A : Tower K T ev} (R : Ring A) (r : ℕ) (v : K) (x : A.level r) :=
  R.act (finCongr (Nat.add_comm 1 r))
    (R.mul 1 r (R.η 1 (OnePoint.some (fun _ => v))) x)

/-- Compare on every compact stage with the standard line inclusion. -/
def comparison {A : Tower K T ev} (R : Ring A) : Prop :=
  ∀ r N, let X := smash (compactify K) (compactify (T r N))
    ∃ f g : BasedMap X (A.level (r+1)), f.hom.HomotopicRel g.hom {X.point} ∧
      ∀ a : Frame K r N, ∃ b, addsLine a b ∧ ∀ v z,
        let x := pairClass (X := compactify K) (Y := compactify (T r N))
          (OnePoint.some z) (OnePoint.some (ev r N (a,v)))
        f x = shift R r z (A.rep a v) ∧ g x = A.rep b (Fin.cons z v)

abbrev Ototal (r N : ℕ) := JointTopology.Bundles.Grass.Tautological ℝ r ↑N
abbrev Otower := Tower ℝ Ototal (fun _ _ => evaluate)

def ordinary : Prop :=
  ∃ (A : Otower) (R : Ring A)
    (d : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1))),
    A.finiteReduction ∧ A.blocks ∧ comparison R ∧
    ∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d r (suspMk _ t x) = shift R r (chart t) x

def oriented : Prop :=
  ∃ (A : SOtower) (R : Ring A)
    (d : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1))),
    A.finiteReduction ∧ A.blocks ∧ comparison R ∧
    ∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d r (suspMk _ t x) = shift R r (chart t) x

/-- On finite representatives the two products agree up to based homotopy
even when the target ranks are identified in order, without a block twist. -/
def swapHomotopy {A : Utower} (R : Ring A) : Prop :=
  ∀ r s N M, let X := smash (compactify (Utotal r N)) (compactify (Utotal s M))
    ∃ f g : BasedMap X (A.level (r+s)), f.hom.HomotopicRel g.hom {X.point} ∧
      ∀ (a : Frame ℂ r N) (b : Frame ℂ s M) v w,
        let x := pairClass (X := compactify (Utotal r N)) (Y := compactify (Utotal s M))
          (OnePoint.some (evaluate (a,v))) (OnePoint.some (evaluate (b,w)))
        f x = R.mul r s (A.rep a v) (A.rep b w) ∧
        g x = R.act (finCongr (Nat.add_comm s r)) (R.mul s r (A.rep b w) (A.rep a v))

def complex : Prop :=
  ∃ (A : Utower) (R : Ring A)
    (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (E : Sequential.SequentialSpectrum.{0}),
    A.finiteReduction ∧ A.blocks ∧ comparison R ∧ swapHomotopy R ∧ interleaves A.level d E ∧
    ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t, chart u⟩ x

def evenSigns : Prop :=
  ∀ n (perm : Equiv.Perm (Fin n)),
    Equiv.Perm.sign (Equiv.prodCongrRight (fun _ : Fin 2 => perm)) = 1

def result : Prop := realModel ∧ ordinary ∧ oriented ∧ complex ∧ evenComparison.{0} ∧ evenSigns

end IndexGeometry.TOP05.ThomRingSpec
