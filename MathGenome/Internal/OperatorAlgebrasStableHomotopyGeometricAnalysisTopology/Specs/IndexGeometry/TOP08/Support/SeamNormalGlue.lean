import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamFrames

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
open TOP05.CollarSpec TOP05.PlaneBundle TOP05.Transport
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P M W : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}

def faceMap {Y : Manifold} (e : Face M Y) : C(M,Y) := ⟨edge e,e.embed.2.continuous⟩

def half (t : I) : CollarTime :=
  ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def upper (t : I) : CollarTime :=
  ⟨(1+t.val)/4,by constructor <;> linarith [t.property.1,t.property.2]⟩

def Compression (s : Stack a b c d) : Prop :=
  ∀ t x, s.shift (atTime d (b.incl x) (half t)) = atTime d (b.incl x) (upper t)

def ProductEnd {Y : Manifold} (e : Face M Y) (k : CollarSpec.Collar Y)
    (f : Y → P × I) (height : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q : Boundary Y, q.val ∈ outer e →
    ∀ t : CollarTime, t.val < ε →
      (f (atTime k q t)).1 = (f q.val).1 ∧ (f (atTime k q t)).2.val = height t.val

/-- The normal bundle of the auxiliary embedding is transported along
the collapse, relative to points outside the compressed collar. -/
structure Collapse (s : Stack a b c d) {m : ℕ} (u : s.W → V m) where
  path : C(I × S.M,S.M)
  start : ∀ y, path (0,y) = y
  shifted : ∀ y, path (1,s.shift y) = y
  band : ∀ t x, path (1,s.strip (t,x)) = edge b x
  fixed : ∀ t y, s.shift y = y → path (t,y) = y
  move : ∀ p : I × S.M, normal s.W u (s.j p.2) ≃ₗ[ℝ] normal s.W u (s.j (path p))
  initial : ∀ y v, (move (0,y) v).val = v.val
  stationary : ∀ t y, s.shift y = y → ∀ v, (move (t,y) v).val = v.val
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,I × S.M))
    (v : ∀ z, normal s.W u (s.j (p z).2)),
    Continuous (fun z => (v z).val) ↔ Continuous (fun z => (move (p z) (v z)).val)

variable [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)

abbrev model := (paddedModel T.E.model R.b.ambient n)
abbrev extended (m : ℕ) := (model T).sum (VBundle.trivial ℝ P m)

/-- A single oriented cylinder model, with the auxiliary ambient block last. -/
structure Target (m : ℕ) where
  ξ : Oriented (cylinder P)
  extra : ℕ
  eqv : ∀ p : cylinder P, (stabilized ξ extra).Fiber p ≃ₗ[ℝ] (extended T m).E p.1
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,P × I))
    (v : ∀ z, (stabilized ξ extra).Fiber (p z)),
    Continuous (fun z => (stabilized ξ extra).point (p z) (v z)) ↔
      Continuous (fun z => (⟨(p z).1,eqv (p z) (v z)⟩ : (extended T m).Total))
  size : ∀ p : cylinder P, (ξ.bundle.part (ξ.bundle.rank p)).rank + extra =
    T.b.r + R.b.ambient + n + m
  sign : ∀ p : cylinder P,
    ∀ g : (model T).F ≃ₗ[ℝ] (model T).E p.1,
      let frame := (orderedProd (padBasis S T.E T.b R.b.ambient) (Pi.basisFun ℝ (Fin m))).map
        ((g.prodCongr (LinearEquiv.refl ℝ _)).trans (eqv p).symm)
      Positive T.right p.1 g ↔ polarity
        ((((blockFrame ξ extra p).reindex finSumFinEquiv).reindex (finCongr (size p))).toMatrix
          frame).det = chartSign ξ p

variable {m : ℕ} {F : C(s.W,P × I)} {o : GEO12.Orientation s.W}

def splitVec (Y : Manifold) {k : ℕ} (u : Y → V k) (y : Y) (t : Tangent Y y)
    (v : normal Y u y) := derivative Y u y t + v.val

def padSize (R : Representative n A) (S : Representative n B) :=
  R.b.ambient + (S.b.ambient + n)

def combine {k j : ℕ} (l : V m) (r : V k) (q : V j) (z : V n) :=
  Fin.append l (Fin.append r (Fin.append q z))

/-- Evaluate on actual normal vectors, comparing in total space to avoid
identifying propositionally equal base points by arbitrary coordinates. -/
def Reads (D : Target T m) (J : Identification s.W o D.ξ F)
    (stage : J.extra = D.extra) (sz : m + padSize R S = J.ambient) (p : s.W) (input : V (m + padSize R S))
    (out : (extended T m).Total) : Prop :=
  ∃ v : normal s.W J.emb p, v.val = resize sz input ∧
    (⟨(F p).1,D.eqv (F p) (stage ▸ J.iso p v)⟩ : (extended T m).Total) = out

def push {Y : Manifold} (j : C(Y,W)) (y : Y) (v : Tangent Y y) : Tangent W (j y) :=
  mfderiv Y.model W.model j y v

/-- On the two original pieces exchange the auxiliary normal and the
old normal by splitting the respective ambient spaces. On the band rotate
the two tangent entries, applying the specified strip isomorphism. -/
structure Realization (F : C(s.W,P × I)) (o : GEO12.Orientation s.W) where
  m : ℕ
  even : Even m
  u : s.W → V m
  regular : Embedded s.W u
  collapse : Collapse s u
  D : Target T m
  J : Identification s.W o D.ξ F
  sz : m + padSize R S = J.ambient
  embedding : ∀ p, J.emb p = resize sz (Fin.append (u p) (0 : V (padSize R S)))
  size : ∀ p : cylinder P, J.ambient = n + (D.ξ.bundle.rank p + J.extra)
  evenRank : ∀ p : cylinder P, Even (D.ξ.bundle.rank p + J.extra)
  stage : J.extra = D.extra
  left : ∀ x (l : normal s.W u (s.i x)) (r : Tangent R.M x)
      (v : normal R.M R.b.emb x) (q : V S.b.ambient) (z : V n),
    Reads T D J stage sz (s.i x) (combine l.val (splitVec R.M R.b.emb x r v) q z)
      ⟨(R.f x).1,(T.d.equiv (R.f x).1 ((T.D.equiv (R.f x) (R.b.iso x v),q),z),
        splitVec s.W u (s.i x) (-(push s.i x r)) l)⟩
  right : ∀ y (l : normal s.W u (s.j (s.shift y))) (r : V R.b.ambient)
      (q : Tangent S.M y) (w : normal S.M S.b.emb y) (z : V n),
    Reads T D J stage sz (s.j (s.shift y)) (combine l.val r (splitVec S.M S.b.emb y q w) z)
      ⟨(S.f y).1,(((T.E.equiv (S.f y) (S.b.iso y w),r),z),
        derivative s.W u (s.j y) (push s.j y q) + (collapse.move (1,s.shift y) l).val)⟩
  strip : ∀ t x (l : normal s.W u (s.j (s.strip (t,x))))
      (r : Tangent R.M (edge a x)) (q : Tangent S.M (edge b x))
      (v : normal R.M R.b.emb (edge a x)) (w : normal S.M S.b.emb (edge b x)) (z : V n)
      (r' : Tangent S.M (edge b x)),
    tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
      tangentMap S.M.model s.W.model s.j ⟨edge b x,r'⟩ →
    let α := Real.cos (Real.pi*t.val/2)
    let β := Real.sin (Real.pi*t.val/2)
    Reads T D J stage sz (s.j (s.strip (t,x)))
      (combine l.val (splitVec R.M R.b.emb (edge a x) r v)
        (splitVec S.M S.b.emb (edge b x) q w) z)
      ⟨sweep h (t,x),(T.u.equiv (t,x)
        ((T.D.equiv (R.f (edge a x)) (R.b.iso (edge a x) v),
          splitVec S.M S.b.emb (edge b x) (α • q + β • r') w),z),
        derivative s.W u (s.j (edge b x)) (push s.j (edge b x) (β • q - α • r')) +
          (collapse.move (1,s.strip (t,x)) l).val)⟩

/-- Product normal coordinates over an outer collar. Both directions are
continuous on families. At time zero the coordinates are the identity.
The comparison in the single target model is independent of collar time. -/
def NormalProduct (G : Realization T F o) {Y : Manifold} (e : Face M Y)
    (k : CollarSpec.Collar Y) (i : C(Y,s.W)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    let U := {p : Boundary Y × CollarTime // p.1.val ∈ outer e ∧ p.2.val < ε}
    let x := fun p : U => i p.val.1.val
    let y := fun p : U => i (atTime k p.val.1 p.val.2)
    let N := normal s.W G.J.emb
    let read := fun (w : s.W) (v : N w) =>
      (⟨(F w).1,G.D.eqv (F w) (G.stage ▸ G.J.iso w v)⟩ : (extended T G.m).Total)
    ∃ L : ∀ p : U, N (x p) ≃ₗ[ℝ] N (y p),
      (∀ p, p.val.2 = timeZero → ∀ v, (L p v).val = v.val) ∧
      (∀ p v, read (y p) (L p v) = read (x p) v) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,U)) (v : ∀ z, N (x (p z))),
        Continuous (fun z => (v z).val) ↔ Continuous (fun z => (L (p z) (v z)).val)

/-- The collar coordinate on either outer end is the old time divided
by three. The left and right formulas in Realization apply throughout
these collars, using the original product comparisons in their models. -/
def realizeType : Prop :=
  ∀ {P M : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M]
    {n : ℕ} {A B : Oriented (cylinder P)}
    (R : Representative n A) (S : Representative n B)
    (a : Face M R.M) (b : Face M S.M)
    (c : CollarSpec.Collar R.M) (d : CollarSpec.Collar S.M)
    (s : Stack a b c d) (h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b)))
    (F : C(s.W,P × I)) (o : GEO12.Orientation s.W),
    Compression s →
    (∀ x, F (s.i x) = ((R.f x).1,portion (R.f x).2)) →
    (∀ x, F (s.j (s.shift x)) = ((S.f x).1,last (S.f x).2)) →
    (∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) →
    ProductEnd a c R.f id → ProductEnd b d S.f (fun t => 1-t) →
    Agrees R s.i o (s.dim.trans R.dim) → Agrees S s.j o (s.dim.trans R.dim) →
    ∀ T : TransportData R S (faceMap a) (faceMap b) s.i s.j h,
    (∃ G : Realization T F o, NormalProduct T G a c s.i ∧ NormalProduct T G b d s.j) ∧
      ProductEnd a c (F ∘ s.i) (fun t => t/3) ∧
      ProductEnd b d (F ∘ s.j) (fun t => 1-t/3)


/-- Product normal coordinates for a comparison after changing the base map. -/
def AdjustedProduct (D : Target T m) (J : Identification s.W o D.ξ F)
    (stage : J.extra = D.extra) {Y : Manifold} (e : Face M Y)
    (k : CollarSpec.Collar Y) (i : C(Y,s.W)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    let U := {p : Boundary Y × CollarTime // p.1.val ∈ outer e ∧ p.2.val < ε}
    let x := fun p : U => i p.val.1.val
    let y := fun p : U => i (atTime k p.val.1 p.val.2)
    let N := normal s.W J.emb
    let read := fun (w : s.W) (v : N w) =>
      (⟨(F w).1,D.eqv (F w) (stage ▸ J.iso w v)⟩ : (extended T m).Total)
    ∃ L : ∀ p : U, N (x p) ≃ₗ[ℝ] N (y p),
      (∀ p, p.val.2 = timeZero → ∀ v, (L p v).val = v.val) ∧
      (∀ p v, read (y p) (L p v) = read (x p) v) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,U)) (v : ∀ z, N (x (p z))),
        Continuous (fun z => (v z).val) ↔ Continuous (fun z => (L (p z) (v z)).val)

def outerCollar {Y : Manifold} (e : Face M Y) (k : CollarSpec.Collar Y)
    (i : C(Y,W)) : Set W :=
  {w | ∃ (q : Boundary Y) (t : CollarTime), q.val ∈ outer e ∧
    t.val < 1/2 ∧ i (atTime k q t) = w}

/-- Lift the collar homotopy in the oriented padded model. The auxiliary
ambient block stays fixed. At the final time, read the transported comparison
on the very same normal vectors, allowing a cast of ambient dimensions. -/
structure Adjustment (G : Realization T F o) (K : C(s.W,P × I)) where
  H : ContinuousMap.Homotopy F K
  relative : ∀ t x, x ∈ bd s.W → H (t,x) = F x ∧ H (t,x) ∈ ends P
  move : ∀ p : I × s.W, (model T).E (F p.2).1 ≃ₗ[ℝ] (model T).E (H p).1
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,I × s.W))
      (v : ∀ z, (model T).E (F (p z).2).1),
    Continuous (fun z => (⟨(F (p z).2).1,v z⟩ : (model T).Total)) ↔
      Continuous (fun z => (⟨(H (p z)).1,move (p z) (v z)⟩ : (model T).Total))
  oriented : ∀ p g, Positive T.right (F p.2).1 g ↔
    Positive T.right (H p).1 (g.trans (move p))
  fixed : ∀ t x, t = 0 ∨ x ∈ Boundary s.W ∨ x ∈ bd s.W ∨
      x ∉ outerCollar a c s.i ∪ outerCollar b d s.j →
    H (t,x) = F x ∧ ∀ v,
      (⟨(H (t,x)).1,move (t,x) v⟩ : (model T).Total) = ⟨(F x).1,v⟩
  J : Identification s.W o G.D.ξ K
  stage : J.extra = G.D.extra
  dim : G.J.ambient = J.ambient
  embedding : ∀ x, J.emb x = resize dim (G.J.emb x)
  size : ∀ p : cylinder P, J.ambient = n + (G.D.ξ.bundle.rank p + J.extra)
  evenRank : ∀ p : cylinder P, Even (G.D.ξ.bundle.rank p + J.extra)
  comparison : ∀ x (v : normal s.W G.J.emb x),
    let z := G.D.eqv (F x) (G.stage ▸ G.J.iso x v)
    ∃ w : normal s.W J.emb x, w.val = resize dim v.val ∧
      (⟨(K x).1,G.D.eqv (K x) (stage ▸ J.iso x w)⟩ : (extended T G.m).Total) =
        ⟨(H (1,x)).1,(move (1,x) z.1,z.2)⟩

/-- Start with boundary values alone. Realize the specified comparisons
over the original stack and straighten them together with the map. -/
def realizeRelativeType : Prop :=
  ∀ {P M : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M]
    {n : ℕ} {A B : Oriented (cylinder P)}
    (R : Representative n A) (S : Representative n B)
    (a : Face M R.M) (b : Face M S.M)
    (c : CollarSpec.Collar R.M) (d : CollarSpec.Collar S.M)
    (s : Stack a b c d) (h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b)))
    (F : C(s.W,P × I)) (o : GEO12.Orientation s.W),
    Compression s →
    (∀ x, F (s.i x) = ((R.f x).1,portion (R.f x).2)) →
    (∀ x, F (s.j (s.shift x)) = ((S.f x).1,last (S.f x).2)) →
    (∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) →
    (∀ x ∈ outer a, (R.f x).2 = 0) → (∀ y ∈ outer b, (S.f y).2 = 1) →
    Agrees R s.i o (s.dim.trans R.dim) → Agrees S s.j o (s.dim.trans R.dim) →
    ∀ T : TransportData R S (faceMap a) (faceMap b) s.i s.j h,
    ∃ (G : Realization T F o) (K : C(s.W,P × I)) (L : Adjustment T G K),
      AdjustedProduct T G.D L.J L.stage a c s.i ∧
      AdjustedProduct T G.D L.J L.stage b d s.j ∧
      ProductEnd a c (K ∘ s.i) (fun t => t/3) ∧
      ProductEnd b d (K ∘ s.j) (fun t => 1-t/3)

end IndexGeometry.TOP08.SeamNormalGlue
