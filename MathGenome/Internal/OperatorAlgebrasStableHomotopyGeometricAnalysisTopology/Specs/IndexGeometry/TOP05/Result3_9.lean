import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_4

noncomputable section
namespace IndexGeometry.TOP05.ThomIsoSpec
open ProductSpec Products Thom KoszulSpec
set_option maxHeartbeats 1000000

abbrev KU (P : Pair.{0}) (q : ℤ) := BundleKSpec.reducedKU q (Products.space P)

structure Data (P : Pair.{0}) (E : PlaneBundle ℂ P.space) (g : E.Metric) where
  compact : CompactSpace (Disk E g)
  haus : T2Space (Disk E g)
  closed : IsClosed (Thom.boundary E g)
  model : Model E g

variable {P Q : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
  {F : PlaneBundle ℂ P.space} {h : F.Metric}
  (A : Data P E g)

def spherePair : Pair.{0} := by
  letI := A.compact
  letI := A.haus
  exact ⟨_,_,A.closed⟩

def relative : Pair.{0} := by
  letI := A.compact
  letI := A.haus
  exact ⟨_,_,A.closed.union (P.closed.preimage (base E g).continuous)⟩

variable (e : Compare.{0}) (r : Pull.{0}) (m : Product.{0})

/-- Pull back the external product along (cube coordinate, projection, disk coordinate).
The second class has degree zero, so the suspension sign is +1. -/
def act (U V W : Pair.{0}) (f : C(W.space,(prod U V).space))
    (l : Set.MapsTo f W.sub (prod U V).sub) (z : K V) (q : ℤ) (x : KU U q) : KU W q :=
  (e W q.natAbs).symm (r (cube W q.natAbs) (prod (cube U q.natAbs) V)
    ⟨fun p => ((p.1,(f p.2).1),(f p.2).2),
      (continuous_fst.prodMk (f.continuous.comp continuous_snd).fst).prodMk
        (f.continuous.comp continuous_snd).snd⟩
    (by
      rintro p (i|i)
      · exact Or.inl (Or.inl i)
      · exact or_assoc.mpr (Or.inr (l i)))
    (m _ _ (e U _ x) z))

def thom (q : ℤ) : KU P q → KU (relative A) q :=
  act e r m P (spherePair A) (relative A)
    ⟨fun p => (base E g p,p),(base E g).continuous.prodMk continuous_id⟩
    (fun _ i => Or.symm i) (RelativeKSpec.mk A.model.rep) q

def Iso : Prop :=
  ∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space) (g : E.Metric) (A : Data P E g) (q : ℤ),
    ∃ a : KU P q ≃+ KU (relative A) q, ∀ x, a x = thom A e r m q x

def Natural : Prop :=
  ∀ {P Q : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    {G : PlaneBundle ℂ Q.space} {k : G.Metric} (A : Data P E g) (B : Data Q G k)
    (f : C(P.space,Q.space)) (l : Set.MapsTo f P.sub Q.sub)
    (a : E.MapOver G f), (∀ x, Function.Bijective (a.linear x)) →
    (∀ x v w, G.inner k (f x) (a.linear x v) (a.linear x w) = E.inner g x v w) →
    ∃ d : C(Disk E g,Disk G k),
      (∀ p, (d p).val = G.point (f (base E g p)) (a.linear _ (E.vector p.val))) ∧
      ∃ b : Set.MapsTo d (relative A).sub (relative B).sub, ∀ (q : ℤ) x,
        thom A e r m q (Products.pull e r P Q q.natAbs f l x) =
          Products.pull e r (relative A) (relative B) q.natAbs d b (thom B e r m q x)

def Independence : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g h : E.Metric}
    (A : Data P E g) (B : Data P E h),
    ∃ d : Disk E g ≃ₜ Disk E h,
      (∀ p, (d p).val = scale E (Real.sqrt (normSq E g p.val / normSq E h p.val)) p.val) ∧
      (∀ p, p ∈ (relative A).sub ↔ d p ∈ (relative B).sub) ∧
      ∃ b : Set.MapsTo d (relative A).sub (relative B).sub, ∀ (q : ℤ) x,
        thom A e r m q x = Products.pull e r (relative A) (relative B) q.natAbs
          ⟨d,d.continuous⟩ b (thom B e r m q x)

def both (A : Data P E g) (B : Data P F h) (c : CompactSpace (ProductDisk E g F h)) : Pair.{0} := by
  letI := A.haus
  letI := B.haus
  letI := c
  exact @Pair.mk (ProductDisk E g F h) _ c inferInstance _ ((prod (relative A) (spherePair B)).closed.preimage
    continuous_subtype_val)

def Iteration : Prop :=
  ∀ {P : Pair.{0}} {E F : PlaneBundle ℂ P.space} {g : E.Metric} {h : F.Metric}
    {k : (E.sum F).Metric}, orthogonal E g F h k →
    ∀ (A : Data P E g) (B : Data P F h) (C : Data P (E.sum F) k),
    ∃ (c : CompactSpace (ProductDisk E g F h)) (d : ProductDisk E g F h ≃ₜ Disk (E.sum F) k),
      (∀ p, (d p).val = scale (E.sum F)
        (Real.sqrt (max (normSq E g p.val.1.val) (normSq F h p.val.2.val) /
          normSq (E.sum F) k (combined E g F h p))) (combined E g F h p)) ∧
      (∀ p, p ∈ (both A B c).sub ↔ d p ∈ (relative C).sub) ∧
      ∃ b : Set.MapsTo d (both A B c).sub (relative C).sub, ∀ (q : ℤ) x,
        act e r m (relative A) (spherePair B) (both A B c)
          ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
          (RelativeKSpec.mk B.model.rep) q (thom A e r m q x) =
        Products.pull e r (both A B c) (relative C) q.natAbs ⟨d,d.continuous⟩ b (thom C e r m q x)

/-- Stronger compact Hausdorff version, hence including all finite CW pairs. -/
def result : Prop :=
  (∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space), Nonempty E.Metric ∧
    (∀ g, Nonempty (Data P E g)) ∧
    ∀ g (F : PlaneBundle ℂ P.space) h, ∃ k, orthogonal E g F h k) ∧
  ∃ t e r m, TensorRing t ∧ Laws m r ∧ Graded e r m t ∧
    Iso e r m ∧ Natural e r m ∧ Independence e r m ∧ Iteration e r m

end IndexGeometry.TOP05.ThomIsoSpec
