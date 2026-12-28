import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_4

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HReplacements.Spec HFiberSystem.Spec HFiberWeak.Spec HFilteredNatural
open HCG.Spec C4_2.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Integer coordinates are column and total degree. The partial map to
the next page is defined on cycles and has kernel the incoming image. -/
structure Pages where
  E : ℤ → ℤ → ℤ → ModuleCat.{w} ℤ
  d : ∀ r p n, E r p n →+ E r (p-r) (n-1)
  next : ∀ r p n, (d r p n).ker →+ E (r+1) p n
  onto : ∀ r p n, 2 ≤ r → Function.Surjective (next r p n)
  exact : ∀ r s m, 2 ≤ r → ∀ x,
    (∃ z : (d r (s-r) (m-1)).ker, z.val = x ∧ next r (s-r) (m-1) z = 0) ↔
    ∃ y, d r s m y = x
  quadrant : ∀ r p n, 2 ≤ r → p < 0 ∨ n < p → Subsingleton (E r p n)

variable (A : Pages.{w})
def Steps (r p n : ℤ) (x : A.E r p n) (y : A.E (r+1) p n) : Prop :=
  ∃ z : (A.d r p n).ker, z.val = x ∧ A.next r p n z = y

def Stable : Prop :=
  ∀ r p n, 0 ≤ n → n+2 ≤ r →
    A.d r p n = 0 ∧ Function.Bijective (A.next r p n)

structure Abutment (T : ℤ → ModuleCat.{w} ℤ) where
  F : ℤ → ∀ n, AddSubgroup (T n)
  mono : ∀ p q n, p ≤ q → F p n ≤ F q n
  below : ∀ p n, p < 0 → F p n = ⊥
  full : ∀ p n, 0 ≤ n → n ≤ p → F p n = ⊤
  gr : ∀ p n, F p n →+ A.E (n+2) p n
  onto : ∀ p n, 0 ≤ n → Function.Surjective (gr p n)
  ker : ∀ p n, 0 ≤ n → ∀ x, gr p n x = 0 ↔ x.val ∈ F (p-1) n

structure PageMap (B : Pages.{w}) where
  f : ∀ r p n, A.E r p n →+ B.E r p n
  comm : ∀ r p n, 2 ≤ r → ∀ x, f r (p-r) (n-1) (A.d r p n x) = B.d r p n (f r p n x)
  step : ∀ r p n, 2 ≤ r → ∀ x y, Steps A r p n x y →
    Steps B r p n (f r p n x) (f (r+1) p n y)

structure Fibration where
  E : TopCat.{u}
  B : TopCat.{u}
  [ge : Generated E]
  [gb : Generated B]
  [cw : CWStructure B]
  s : C(E,B)
  serre : C1_5.Spec.IsSerreFibration s
attribute [instance] Fibration.ge Fibration.gb Fibration.cw

structure Square (X Y : Fibration.{u}) where
  e : C(X.E,Y.E)
  b : C(X.B,Y.B)
  w : ∀ x, Y.s (e x) = b (X.s x)

variable (M : Type v) [AddCommGroup M] (X Y : Fibration.{u})
abbrev total (n : ℤ) := C4_4.HSpace M X.E n
abbrev push (g : Square X Y) (n : ℤ) :=
  (homologyMap ((K M).map (TopCat.ofHom g.e)) n).hom.toAddMonoidHom

structure Sequence (r : Rules.{u,v}) where
  T : Moves X.s
  correct : Correct X.s T
  act : ∀ q, HA X.s T M q
  pages : Pages.{max u v}
  abut : Abutment pages (total M X)
  second : ∀ p q : ℕ, pages.E 2 p ((p : ℤ)+q) ≃+
    (chains r (emptyPair X.B) (system (act q))).homology p

variable {M X Y} {r : Rules.{u,v}} (S : Sequence M X r) (U : Sequence M Y r)
  (g : Square X Y)

def Natural (f : PageMap S.pages U.pages) : Prop :=
  (∀ p n x, x ∈ S.abut.F p n → push M X Y g n x ∈ U.abut.F p n) ∧
  (∀ p n, 0 ≤ n → ∀ x y, y.val = push M X Y g n x.val →
    f.f (n+2) p n (S.abut.gr p n x) = U.abut.gr p n y) ∧
  ∀ q : ℕ, ∃ (F : ∀ x, C(hofib X.s x,hofib Y.s (g.b x)))
    (a : system (S.act q) ⟶ pullback (TopCat.ofHom g.b) (system (U.act q))),
    (∀ x y, F x y = image X.s Y.s g.e g.b g.w y) ∧
    (∀ x, a.app ⟨x⟩ = (H M q).map (TopCat.ofHom (F x))) ∧
    ∀ (p : ℕ) z, U.second p q (f.f 2 p ((p : ℤ)+q) z) =
      homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) g.b) a) p (S.second p q z)

def Approximation : Prop :=
  ∃ (c : CellularMap X.B Y.B) (J : g.b.Homotopy c.map)
    (G : C(mappingPath X.s,mappingPath Y.s)),
    HLayerMap.Over X.s Y.s c.map G ∧
    (∀ n, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B n) (pathProj Y.s ⁻¹' skeletonLT Y.B n)) ∧
    ∀ x (y : hofib X.s x), G (HCG.forgetK y).val =
      (HCG.forgetK (move Y.s (J.evalAt x) (image X.s Y.s g.e g.b g.w y))).val

def Replacement : Prop :=
  ∃ F : C(mappingPath X.s,mappingPath Y.s), HLayerMap.Over X.s Y.s g.b F ∧
    ∀ x, pathSource Y.s (F x) = g.e (pathSource X.s x) ∧
      ∀ t, HCG.forgetK (HCG.forgetK (F x)).val.2 t = g.b (HCG.forgetK (HCG.forgetK x).val.2 t)

def Survives (p n : ℤ) (x : A.E 2 p n) (y : A.E (n+2) p n) : Prop :=
  ∃ z : ∀ i, A.E i p n, z 2 = x ∧ z (n+2) = y ∧
    ∀ i, 2 ≤ i → i < n+2 → Steps A i p n (z i) (z (i+1))

def Bottom (n : ℕ) : Prop :=
  ∃ e : S.pages.E 2 n n ≃+ C4_4.HSpace M X.B n,
    ∀ y : S.abut.F n n,
      Survives S.pages n n
        (e.symm (homologyMap ((K M).map (TopCat.ofHom X.s)) (n : ℤ) y.val))
        (S.abut.gr n n y)

abbrev FiberGroup (M : Type v) [AddCommGroup M] (X : Fibration.{u}) (b : X.B) (n : ℕ) :=
  C4_4.HSpace M (TopCat.of (hofib X.s b)) n

def relations (b : X.B) (n : ℕ) : AddSubgroup (FiberGroup M X b n) :=
  AddSubgroup.closure {y | ∃ (g : Path b b) (x : FiberGroup M X b n),
    y = homologyMap ((K M).map (TopCat.ofHom (S.T g))) (n : ℤ) x - x}

def Column (b : X.B) (n : ℕ) : Prop :=
  ∃ (edge : S.pages.E 2 0 n →+ S.abut.F 0 n)
    (enter : FiberGroup M X b n →+ S.pages.E 2 0 n)
    (j : C(Fiber X.s b,hofib X.s b)) (k : TopCat.of (Fiber X.s b) ⟶ X.E),
    Constant X.s b j ∧ (∀ x, k x = (HCG.forgetK x).val) ∧
    (∀ x, Survives S.pages 0 n x (S.abut.gr 0 n (edge x))) ∧
    (∀ y, (edge (enter (homologyMap ((K M).map (TopCat.ofHom j)) (n : ℤ) y))).val =
      homologyMap ((K M).map k) (n : ℤ) y) ∧
    (ConnectedSpace X.B → Function.Surjective enter ∧ enter.ker = relations S b n)

def Edges : Prop :=
  (∀ b : X.B, PathConnectedSpace (Fiber X.s b)) →
    ∀ n : ℕ, Bottom S n ∧ ∀ b ∈ skeletonLT X.B 1, Column S b n

/-- Elementwise description of the filtered colimit, including coherence. -/
def Colimit (D : ℕ → Type w) [∀ i, AddCommGroup (D i)] {L : Type w} [AddCommGroup L]
    (t : ∀ i j : ℕ, i ≤ j → D i →+ D j) (a : ∀ i, D i →+ L) : Prop :=
  (∀ i x, t i i le_rfl x = x) ∧
  (∀ i j k h l x, t j k l (t i j h x) = t i k (h.trans l) x) ∧
  (∀ i j h x, a j (t i j h x) = a i x) ∧
  (∀ y, ∃ i x, a i x = y) ∧
  (∀ i x, a i x = 0 → ∃ j h, t i j h x = 0)

structure Tower (X : Fibration.{u}) where
  stage : ℕ → Fibration.{u}
  inc : ∀ i, Square (stage i) X
  embB : ∀ i, Topology.IsEmbedding (inc i).b
  embE : ∀ i, Topology.IsEmbedding (inc i).e
  base : ∀ i, Set.range (inc i).b = skeletonLT X.B (i+1)
  space : ∀ i, Set.range (inc i).e = X.s ⁻¹' skeletonLT X.B (i+1)
  cells : ∀ i p, skeletonLT (stage i).B p = (inc i).b ⁻¹' skeletonLT X.B p
  link : ∀ i j : ℕ, i ≤ j → Square (stage i) (stage j)
  compB : ∀ i j h x, (inc j).b ((link i j h).b x) = (inc i).b x
  compE : ∀ i j h x, (inc j).e ((link i j h).e x) = (inc i).e x

variable (D : ∀ X : Fibration.{u}, Sequence M X r)
  (f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages)

def Exhaustion (X : Fibration.{u}) : Prop :=
  ∃ t : Tower X,
    (∀ i, Replacement (t.inc i)) ∧ (∀ i j h, Replacement (t.link i j h)) ∧
    (∀ n : ℤ, Colimit (fun i => total M (t.stage i) n)
      (fun i j h => push M _ _ (t.link i j h) n) (fun i => push M _ _ (t.inc i) n)) ∧
    (∀ a p n : ℤ, 2 ≤ a → Colimit (fun i => (D (t.stage i)).pages.E a p n)
      (fun i j h => (f (t.link i j h)).f a p n) (fun i => (f (t.inc i)).f a p n)) ∧
    (∀ (p : ℕ) n, (D X).abut.F p n = (push M _ _ (t.inc p) n).range) ∧
    ∀ p n y, y ∈ (D X).abut.F p n ↔
      ∃ i x, x ∈ (D (t.stage i)).abut.F p n ∧ push M _ _ (t.inc i) n x = y

def Comparison (f : PageMap S.pages U.pages) : Prop :=
  (∀ p q : ℕ, Function.Bijective (f.f 2 p ((p : ℤ)+q))) →
    ∀ n : ℕ, Function.Bijective (push M X Y g n)

def result : Prop :=
  ∃ r : Rules.{u,v}, ∀ (M : Type v) [AddCommGroup M],
    ∃ (D : ∀ X : Fibration.{u}, Sequence M X r)
      (f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages),
      (∀ X, Stable (D X).pages ∧ Edges (D X) ∧ Exhaustion D f X) ∧
      ∀ {X Y} (g : Square X Y), Approximation g ∧ Natural (D X) (D Y) g (f g) ∧
        Comparison (D X) (D Y) g (f g)

end JointTopology.Homotopy.HInfiniteSerre
