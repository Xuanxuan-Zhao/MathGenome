import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapSection

noncomputable section
namespace IndexGeometry.TOP08.CapSection
open SimpleMaps KernelSpec DeckSpec CapSectionSpec
open scoped MonoidAlgebra
universe u
set_option backward.isDefEq.respectTransparency false

theorem identityPairs : IdentityPairs.{u} := by
  intro G _ D
  refine ⟨fun i => (shear (D.d i)).symm, fun _ _ _ => rfl, ?_⟩
  intro i a b
  change (D.d i (a + D.d (i+1) b), a + D.d (i+1) b - D.d (i+1) b) =
    (0 + D.d i a, a)
  simp [D.dd]

variable {G : Type u} [Group G] {C D K : Chains G}

def splitEquiv (f : Map C D) (k : Fiber f K) (j : Map D C)
    (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)) (i : ℤ) :
    (K.V i × D.V i) ≃ₗ[ℤ[G]] (C.V i × D.V i × D.V (i+1)) where
  toFun z :=
    let w := (k.e i).symm z.1
    let c := w.2 + j.app i z.2
    (c,z.2 - f.app i c,w.1 + H i z.2)
  invFun z :=
    let x := z.2.1 + f.app i z.1
    (k.e i (z.2.2 - H i x,z.1 - j.app i x),x)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    ext <;> simp <;> abel
  map_smul' r z := by
    simp [smul_add,smul_sub]

theorem strictify : Strictify.{u} := by
  intro G _ C D K f k j hj
  obtain ⟨H,hH⟩ := hj
  let E := splitEquiv f k j H
  have eqn (i : ℤ) b c x : E i (k.e i (b,c),x) =
      (c + j.app i x,x - f.app i (c + j.app i x),b + H i x) := by
    simp [E,splitEquiv]
  refine ⟨H,E,eqn,?_,?_⟩
  · intro i z x
    obtain ⟨⟨b,c⟩,rfl⟩ := (k.e i).surjective z
    rw [eqn]
    simp [proj]
  intro i z x
  obtain ⟨⟨b,c⟩,rfl⟩ := (k.e (i+1)).surjective z
  have hx : x = f.app (i+1) (j.app (i+1) x) + D.d (i+1) (H (i+1) x) + H i (D.d i x) :=
    hH i x
  rw [eqn,k.bd,eqn]
  simp only [augD,map_add,map_sub,f.comm,j.comm,Prod.mk.injEq]
  refine ⟨trivial,trivial,?_⟩
  calc
    _ = x - (f.app (i+1) (j.app (i+1) x) + D.d (i+1) (H (i+1) x)) -
        (D.d (i+1) b + f.app (i+1) c) := by abel
    _ = _ := by rw [sub_eq_iff_eq_add.mpr (hx.trans (add_comm _ _))]; abel

open PDSpec LocalSpec

theorem intervening : Intervening.{u} := by
  intro X Y n A B f z w hf
  obtain ⟨_,c,b,hc,hb,he⟩ := hf
  refine ⟨c,hc,?_⟩
  intro t ht
  rw [he]
  have hz : cls (b - t) = 0 := by
    unfold cls at *
    rw [map_sub,hb,ht,sub_self]
  have h := (Submodule.Quotient.mk_eq_zero (nullCycles B n)).mp hz
  obtain ⟨v,hv⟩ := h
  refine ⟨v,?_⟩
  rw [← map_sub]
  exact hv


section Lifting
/- E may be the reversed singular cochains. Only D needs bounded free terms. -/
variable {E : ℤ → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module ℤ[G] (E i)]
  (δ : ∀ i, E (i+1) →ₗ[ℤ[G]] E i)
  (cap : ∀ i, E i →ₗ[ℤ[G]] D.V i)
  (comm : ∀ i x, D.d i (cap (i+1) x) = cap i (δ i x))
  (inj : ∀ i x, δ i x = 0 → (∃ y, D.d (i+1) y = cap (i+1) x) →
    ∃ a, δ (i+1) a = x)
  (sur : ∀ i y, D.d i y = 0 → ∃ a b, δ i a = 0 ∧
    cap (i+1) a + D.d (i+1) b = y)

include comm inj sur in
theorem liftCycle (i : ℤ) (x : E (i+1)) (y : D.V (i+1+1))
    (hx : δ i x = 0) (hy : D.d (i+1) y = cap (i+1) x) :
    ∃ a b, δ (i+1) a = x ∧ cap (i+1+1) a + D.d (i+1+1) b = y := by
  obtain ⟨a,ha⟩ := inj i x hx ⟨y,hy⟩
  obtain ⟨z,b,hz,hb⟩ := sur (i+1) (y - cap (i+1+1) a) (by
    rw [map_sub,comm,ha,hy,sub_self])
  exact ⟨a+z,b,by rw [map_add,ha,hz,add_zero],
    by rw [map_add,add_assoc (cap _ a),hb,add_sub_cancel]⟩

def Solves (A : ∀ i, D.V i →ₗ[ℤ[G]] E i)
    (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)) (i : ℤ) : Prop :=
  (δ i ∘ₗ A (i+1) = A i ∘ₗ D.d i) ∧
    cap (i+1) ∘ₗ A (i+1) + D.d (i+1) ∘ₗ H (i+1) = LinearMap.id - H i ∘ₗ D.d i

include comm inj sur in
theorem liftNext (A : ∀ i, D.V i →ₗ[ℤ[G]] E i)
    (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)) (i : ℤ)
    (h : Solves δ cap A H i) :
    ∃ (a : D.V (i+1+1) →ₗ[ℤ[G]] E (i+1+1))
      (b : D.V (i+1+1) →ₗ[ℤ[G]] D.V (i+1+1+1)),
      δ (i+1) ∘ₗ a = A (i+1) ∘ₗ D.d (i+1) ∧
      cap (i+1+1) ∘ₗ a + D.d (i+1+1) ∘ₗ b = LinearMap.id - H (i+1) ∘ₗ D.d (i+1) := by
  have aux (x : D.V (i+1+1)) := liftCycle δ cap comm inj sur i
    (A (i+1) (D.d (i+1) x)) (x - H (i+1) (D.d (i+1) x)) (by
      simpa [D.dd] using LinearMap.congr_fun h.1 (D.d (i+1) x)) (by
      have hh := LinearMap.congr_fun h.2 (D.d (i+1) x)
      simp [D.dd] at hh
      rw [map_sub,sub_eq_iff_eq_add]
      exact hh.symm)
  let B := Pi.basisFun ℤ[G] (Fin (D.r (i+1+1)))
  choose a b ha hb using fun j => aux (B j)
  refine ⟨B.constr ℤ a,B.constr ℤ b,B.ext ?_,B.ext ?_⟩
  · intro j
    simpa only [LinearMap.comp_apply,Module.Basis.constr_basis] using ha j
  · intro j
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply,Module.Basis.constr_basis]
    exact hb j

theorem solvesZero (A : ∀ i, D.V i →ₗ[ℤ[G]] E i)
    (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)) (i : ℤ) (hr : D.r (i+1) = 0) :
    Solves δ cap A H i := by
  have hz (x : D.V (i+1)) : x = 0 := by
    funext j
    have := j.isLt
    omega
  constructor <;> apply LinearMap.ext <;> intro x <;> rw [hz x,map_zero,map_zero]

include comm inj sur in
theorem liftCap :
    ∃ (A : ∀ i, D.V i →ₗ[ℤ[G]] E i) (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)),
      ∀ i, Solves δ cap A H i := by
  obtain ⟨l,r,bd⟩ := D.bounded
  have partialLift (n : ℕ) :
      ∃ (A : ∀ i, D.V i →ₗ[ℤ[G]] E i) (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1)),
        ∀ i, i ≤ l-2+n → Solves δ cap A H i := by
    induction n with
    | zero => exact ⟨0,0,fun i hi => solvesZero δ cap _ _ i (bd _ (by omega))⟩
    | succ n ih =>
      obtain ⟨A,H,h⟩ := ih
      let t := l-2+(n : ℤ)
      obtain ⟨a,b,ha,hb⟩ := liftNext δ cap comm inj sur A H t (h t le_rfl)
      refine ⟨Function.update A (t+1+1) a,Function.update H (t+1+1) b,?_⟩
      intro i hi
      by_cases he : i = t+1
      · subst i
        unfold Solves
        rw [Function.update_self,Function.update_self,Function.update_of_ne (by omega : t+1 ≠ t+1+1),
          Function.update_of_ne (by omega : t+1 ≠ t+1+1)]
        exact ⟨ha,hb⟩
      · have hi' : i ≤ t := by omega
        unfold Solves
        simp only [Function.update_of_ne (by omega : i+1 ≠ t+1+1),
          Function.update_of_ne (by omega : i ≠ t+1+1)]
        exact h i hi'
  obtain ⟨A,H,h⟩ := partialLift (r-l+2).toNat
  refine ⟨A,H,fun i => ?_⟩
  by_cases hi : i+1 ≤ r
  · apply h; omega
  · exact solvesZero δ cap _ _ i (bd _ (by omega))


def evalMap (A : ∀ i, D.V i →ₗ[ℤ[G]] E i)
    (ha : ∀ i, δ i ∘ₗ A (i+1) = A i ∘ₗ D.d i)
    (m : ∀ i, E i →ₗ[ℤ[G]] C.V i)
    (hm : ∀ i x, C.d i (m (i+1) x) = m i (δ i x)) : Map D C where
  app i := m i ∘ₗ A i
  comm i x := by
    simp only [LinearMap.comp_apply, hm]
    exact congrArg (m i) (LinearMap.congr_fun (ha i) x)

include comm inj sur in
theorem capSplitting (p : Map C D) (k : Fiber p K)
    (m : ∀ i, E i →ₗ[ℤ[G]] C.V i)
    (hm : ∀ i x, C.d i (m (i+1) x) = m i (δ i x))
    (N : ∀ i, E i →ₗ[ℤ[G]] D.V (i+1))
    (natural : ∀ i x, cap (i+1) x = p.app (i+1) (m (i+1) x) +
      D.d (i+1) (N (i+1) x) + N i (δ i x)) :
    ∃ (A : ∀ i, D.V i →ₗ[ℤ[G]] E i) (j : Map D C) (h : Map D D),
      (∀ i, δ i ∘ₗ A (i+1) = A i ∘ₗ D.d i) ∧
      (∀ i, j.app i = m i ∘ₗ A i) ∧ (∀ i, h.app i = cap i ∘ₗ A i) ∧
      Homotopic (comp p j) h ∧ Homotopic h (identity D) ∧
      Homotopic (comp p j) (identity D) ∧ Split p k j := by
  obtain ⟨A,H,hA⟩ := liftCap δ cap comm inj sur
  have ha := fun i => (hA i).1
  let j := evalMap δ A ha m hm
  let h := evalMap δ A ha cap comm
  have h₁ : Homotopic (comp p j) h := by
    refine ⟨fun i => N i ∘ₗ A i, fun i x => ?_⟩
    have eq : δ i (A (i+1) x) = A i (D.d i x) := LinearMap.congr_fun (ha i) x
    simpa only [eq, h, j, evalMap,comp,LinearMap.comp_apply] using natural i (A (i+1) x)
  have h₂ : Homotopic h (identity D) := by
    refine ⟨H,fun i x => ?_⟩
    exact (eq_sub_iff_add_eq.mp (LinearMap.congr_fun (hA i).2 x)).symm
  have h₃ : Homotopic (comp p j) (identity D) := by
    obtain ⟨F,hF⟩ := h₁
    obtain ⟨T,hT⟩ := h₂
    refine ⟨F+T,fun i x => ?_⟩
    rw [hT,hF]
    simp only [Pi.add_apply,LinearMap.add_apply,map_add]
    abel
  exact ⟨A,j,h,ha,fun _ => rfl,fun _ => rfl,h₁,h₂,h₃,strictify p k j h₃⟩

end Lifting

open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open P202Specs.AlexanderWhitney KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.SingularChains (Simplex simplexEquiv face chainMap)
open CategoryTheory
section Geometry
variable {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
    {b : Y} {W : Set Y} {n : ℕ}
    {E : ℤ → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module (groupRing b) (E i)]
    {δ : ∀ i, E (i+1) →ₗ[groupRing b] E i}

/-- Coordinates on a reversed cochain model, truncated to cocycles at q = 0. -/
structure Front (b : Y) (W : Set Y) (n : ℕ)
    {E : ℤ → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module (groupRing b) (E i)]
    (δ : ∀ i, E (i+1) →ₗ[groupRing b] E i) where
  val : ∀ p q : ℕ, p+q=n → Simplex (Total (ContinuousMap.id Y) b) p →
    E q →ₗ[groupRing b] groupRing b
  rel : ∀ p q e s, (∀ t, (simplexEquiv (Total (ContinuousMap.id Y) b) p s t).val.1 ∈ W) → val p q e s = 0
  deck : ∀ p q e s t (g : Pi1 Y b), (∀ r, simplexEquiv (Total (ContinuousMap.id Y) b) p t r = move (f := ContinuousMap.id Y) g (simplexEquiv (Total (ContinuousMap.id Y) b) p s r)) →
    ∀ x, val p q e t x = val p q e s x * MonoidAlgebra.single g⁻¹ 1
  comm : ∀ p q (e : p+(q+1)=n) s x,
    val (p+1) q (by omega) s (δ q x) =
      (-1 : ℤ)^(p+1) • ∑ i : Fin (p+2), (-1 : ℤ)^i.val • val p (q+1) e (face i s) x
  closed : ∀ s x, (∑ i : Fin (n+2), (-1 : ℤ)^i.val • val n 0 rfl (face i s) x) = 0

def Front.precompose (T : Front b W n δ) {D : Chains (Pi1 Y b)}
    (A : ∀ i, D.V i →ₗ[groupRing b] E i)
    (ha : ∀ i, δ i ∘ₗ A (i+1) = A i ∘ₗ D.d i) : InverseCo b W n D where
  val p q e s := T.val p q e s ∘ₗ A q
  rel p q e s hs := by rw [T.rel p q e s hs,LinearMap.zero_comp]
  deck p q e s t g h x := T.deck p q e s t g h (A q x)
  comm p q e s x := by
    have eq : δ q (A (q+1 : ℕ) x) = A q (D.d q x) := LinearMap.congr_fun (ha q) x
    simp only [LinearMap.comp_apply,← eq]
    exact T.comm p q e s _
  closed s x := T.closed s (A 0 x)

def Front.formula (T : Front b W n δ) {f : C(X,Y)} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices f b A}
    [CWStructure (DeckSpec.Space f b)] (P : Frame f b A ω l)
    {C : Chains (Pi1 Y b)} (a : Enumeration P C)
    (c : P202Specs.SingularChains.Chains ℤ X n)
    (m₀ : ∀ i, E i →ₗ[groupRing b] C.V i) : Prop :=
  ∃ (s : Simplex X n → Simplex (Total f b) n)
    (t : Simplex X n → Simplex (Total (ContinuousMap.id Y) b) n),
    (∀ r y, (simplexEquiv (Total f b) n (s r) y).val.1 = simplexEquiv X n r y) ∧
    (∀ r y, (simplexEquiv (Total (ContinuousMap.id Y) b) n (t r) y).val.2 = (simplexEquiv (Total f b) n (s r) y).val.2) ∧
    (∀ i : ℤ, (n : ℤ) < i → m₀ i = 0) ∧
    ∀ (p q : ℕ) (e : p+q=n) x i, m₀ q x i =
      c.sum fun r m => m • (T.val p q e (interval (t r) 0 p (by omega)) x *
        Framed.down P q (Singular.π (Total f b) P.B.carrier q
          (Finsupp.single (interval (s r) p q e.le) 1)) (a.index q i))

omit [CWStructure Y] in
theorem Front.capped (T : Front b W n δ) {f : C(X,Y)} {U : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices f b U}
    [CWStructure (DeckSpec.Space f b)] {P : Frame f b U ω l}
    {C D : Chains (Pi1 Y b)} {a : Enumeration P C}
    {c : P202Specs.SingularChains.Chains ℤ X n}
    {m : ∀ i, E i →ₗ[groupRing b] C.V i}
    (hm : T.formula (X := X) P a c m)
    {A : ∀ i, D.V i →ₗ[groupRing b] E i}
    (ha : ∀ i, δ i ∘ₗ A (i+1) = A i ∘ₗ D.d i)
    (j : Map D C) (hj : ∀ i, j.app i = m i ∘ₗ A i) :
    Capped (X := X) (Y := Y) P a (T.precompose A ha) c j := by
  obtain ⟨s,t,hs,ht,hi,h⟩ := hm
  refine ⟨s,t,hs,ht,fun i e => ?_,fun p q e x i => ?_⟩
  · rw [hj,hi i e,LinearMap.zero_comp]
  · rw [hj]
    exact h p q e (A q x) i

/-- Geometric comparison constructed in Reversed.comparison.
The injectivity and surjectivity fields are the two homology tests for the
target cap, with no chosen inverse. -/
structure Model {f : X ⟶ Y} {U : Subcomplex X} {V : Subcomplex Y}
    {ω : ∀ k, DiskOrientation.{u} k} {l : Choices f.hom b U}
    {r : Choices (ContinuousMap.id Y) b V}
    [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
    {P : Frame f.hom b U ω l} {Q : Frame (ContinuousMap.id Y) b V ω r}
    {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
    (W : Set Y) (c : P202Specs.SingularChains.Chains ℤ X n) (p : Map C D) where
  co : ℤ → Type u
  [add : ∀ i, AddCommGroup (co i)]
  [modu : ∀ i, Module (groupRing b) (co i)]
  diff : ∀ i, co (i+1) →ₗ[groupRing b] co i
  front : Front b W n diff
  source : ∀ i, co i →ₗ[groupRing b] C.V i
  target : ∀ i, co i →ₗ[groupRing b] D.V i
  sourceFormula : front.formula (X := X) P a c source
  targetFormula : front.formula (X := Y) Q d (((chainMap ℤ ℤ f).f n).hom c) target
  sourceComm : ∀ i x, C.d i (source (i+1) x) = source i (diff i x)
  targetComm : ∀ i x, D.d i (target (i+1) x) = target i (diff i x)
  inj : ∀ i x, diff i x = 0 → (∃ y, D.d (i+1) y = target (i+1) x) →
    ∃ v, diff (i+1) v = x
  sur : ∀ i y, D.d i y = 0 → ∃ v w, diff i v = 0 ∧
    target (i+1) v + D.d (i+1) w = y
  N : ∀ i, co i →ₗ[groupRing b] D.V (i+1)
  natural : ∀ i x, target (i+1) x = p.app (i+1) (source (i+1) x) +
      D.d (i+1) (N (i+1) x) + N i (diff i x)

end Geometry

def ComparisonNeeded : Prop :=
  ∀ {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : H A.carrier n) (w : H B.carrier n) (f : X ⟶ Y) (b : Y),
    finitePair.{u,u} A n z → finitePair.{u,u} B n w → pairDegreeOne f z w →
    ∀ (U : Subcomplex X) (V : Subcomplex Y) (W : Set Y),
    ((U.carrier = ∅ ∧ V.carrier = ∅ ∧ W = B.carrier) ∨
      (U = A ∧ V = B ∧ W = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{u} k) (l : Choices f.hom b U)
      (r : Choices (ContinuousMap.id Y) b V)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
      {C D K : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
      (m : ∀ k, Rows b U k →ₗ[groupRing b] Rows b V k)
      (p : Map C D) (_k : Fiber p K),
      inducedRows P Q f.hom m →
      (∀ (t : ℕ) i j, p.app t (Pi.single i 1) j =
        m t (Finsupp.single (a.index t i) 1) (d.index t j)) →
      ∀ c : cycles A.carrier n, cls c = z →
      ∀ t : cycles B.carrier n, cls t = w → ((chainMap ℤ ℤ f).f n).hom c.val = t.val →
      Nonempty (Model (f := f) (n := n) a d W c.val p)

theorem sectionsOfComparison (cmp : ComparisonNeeded.{u}) : Sections.{u} := by
  intro X Y _ _ _ A B n z w f b hA hB hf U V W hUV ω l r _ _ P Q C D K a d m p k hm hp
  obtain ⟨hmap,c,t,hc,ht,he⟩ := hf
  obtain ⟨M⟩ := cmp A B n z w f b hA hB (by exact ⟨hmap,c,t,hc,ht,he⟩)
    U V W hUV ω l r P Q a d m p k hm hp c hc t ht he
  let := M.add
  let := M.modu
  obtain ⟨L,j,h,hl,hj,hh,hn,hi,hs,hk⟩ :=
    capSplitting M.diff M.target M.targetComm M.inj M.sur p k M.source M.sourceComm M.N M.natural
  exact ⟨c,M.front.precompose L hl,j,h,hc,
    M.front.capped (X := X) M.sourceFormula hl j hj,
    M.front.capped (X := Y) M.targetFormula hl h hh,hn,hi,hs,hk⟩


open Convexity Convexity.StdSimplex
abbrev Param (n : ℕ) := StdSimplex ℝ (Fin (n+1))

def expansion (n : ℕ) : C(unitInterval × Param n, Param n) where
  toFun t := convexCombPair (R := ℝ) (unitInterval.symm t.1) t.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (.single 0) t.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_apply,unitInterval.coe_symm_eq,weights_convexCombPair,
      Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hw : Continuous (fun x : Param n => x.weights i) :=
      (continuous_apply i).comp (isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul (hw.comp continuous_snd))

theorem simplexLift {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
    {p : Z → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    {n : ℕ} (s : C(Param n,X)) : ∃ t : C(Param n,Z), ∀ x, p (t x) = s x := by
  obtain ⟨z,hz⟩ := hs (s (.single 0))
  let h := s.comp (expansion n)
  let a : C(Param n,Z) := ContinuousMap.const _ z
  have h0 : ∀ x, h (0,x) = p (a x) := by
    intro x
    simp [h,a,expansion,hz]
  let L := hp.liftHomotopy h a h0
  refine ⟨⟨fun x => L (1,x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro x
  change p (L (1,x)) = _
  exact (congrFun (hp.liftHomotopy_lifts h a h0) (1,x)).trans (by simp [h,expansion])

theorem compatibleLifts {X Y : TopCat.{u}} (f : C(X,Y)) (b : Y)
    (hp : IsCoveringMap (DeckSpec.projection f b))
    (hs : Function.Surjective (DeckSpec.projection f b)) (n : ℕ) :
    ∃ (s : Simplex X n → Simplex (Total f b) n)
      (t : Simplex X n → Simplex (Total (ContinuousMap.id Y) b) n),
      (∀ r y, (simplexEquiv (Total f b) n (s r) y).val.1 = simplexEquiv X n r y) ∧
      (∀ r y, (simplexEquiv (Total (ContinuousMap.id Y) b) n (t r) y).val.2 =
        (simplexEquiv (Total f b) n (s r) y).val.2) := by
  let F : C(DeckSpec.Space f b,DeckSpec.Space (ContinuousMap.id Y) b) :=
    ⟨fun x => ⟨(f x.val.1,x.val.2),x.property⟩, by
      apply Continuous.subtype_mk
      exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  choose l hl using fun r : Simplex X n => simplexLift hp hs (simplexEquiv X n r)
  refine ⟨fun r => (simplexEquiv (Total f b) n).symm (l r),
    fun r => (simplexEquiv (Total (ContinuousMap.id Y) b) n).symm (F.comp (l r)),?_,?_⟩
  · intro r y
    rw [Equiv.apply_symm_apply]
    exact hl r y
  · intro r y
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl


open JointTopology.CellComparison P202Specs.RelativeSingularChains
open HomologicalComplex

/-- Naturality in the singular-to-cellular direction, including the deck
action on the chain homotopy. -/
theorem downNatural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {a : Action G A} {b : Action G B} (P : Comparison a) (Q : Comparison b)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (hf : ∀ g x, f.map ((a.act g).map x) = (b.act g).map (f.map x)) :
    ∃ F : CCell A ⟶ CCell B, (∀ n, F.f n = layerPush A B f h n) ∧
    ∃ L : Homotopy (push A B f h ≫ Q.e.inv) (P.e.inv ≫ F),
      ∀ g i j, (leftS a g).f i ≫ L.hom i j = L.hom i j ≫ leftC b g j := by
  obtain ⟨F,hF,K,hK⟩ := naturality a b P Q (MonoidHom.id G) f h hf
  let S := push A B f h
  have hc (g : G) (n : ℕ) : leftC a g n ≫ F.f n = F.f n ≫ leftC b g n := by
    rw [hF]
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (hf g x.val)))
  have hs (g : G) (i : ℕ) : (leftS a g).f i ≫ S.f i = S.f i ≫ (leftS b g).f i := by
    suffices (leftS a g ≫ S) = (S ≫ leftS b g) by rw [← comp_f,← comp_f,this]
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact hf g x))
  let L₁ := (P.e.homotopyInvHomId.compRightId (S ≫ Q.e.inv)).symm
  let L₂ := (K.compLeft P.e.inv).compRight Q.e.inv
  let L₃ := Q.e.homotopyHomInvId.compLeftId (P.e.inv ≫ F)
  refine ⟨F,hF,L₁.trans ((Homotopy.ofEq (by simp [S])).trans
    (L₂.trans ((Homotopy.ofEq (by simp)).trans L₃))),?_⟩
  intro g i j
  simp only [Homotopy.trans_hom,Homotopy.ofEq_hom,Pi.zero_apply,zero_add,L₁,L₂,L₃,
    Homotopy.symm_hom, Homotopy.compLeftId, Homotopy.compRightId,
    Homotopy.compLeft_hom, Homotopy.compRight_hom, comp_f, add_zero,
    Preadditive.comp_add, Preadditive.add_comp,Preadditive.comp_neg,Preadditive.neg_comp]
  have hk : leftC a g i ≫ K.hom i j = K.hom i j ≫ (leftS b g).f j := hK g i j
  simp only [← Category.assoc,P.singular,P.backward]
  simp only [Category.assoc,hs,hk,hc]
  simp only [← Category.assoc,Q.backward,Q.cells]

open P202Specs.SingularChains (boundary faceInclusion)
set_option maxHeartbeats 500000

namespace Reversed
variable {Y : TopCat.{u}} (b : Y) (W : Set Y) (n : ℕ)

abbrev Lifted (p : ℕ) := Simplex (Total (ContinuousMap.id Y) b) p
abbrev Values (p : ℕ) := Lifted b p → groupRing b

def alt (p : ℕ) : Values b p →ₗ[groupRing b] Values b (p+1) where
  toFun a s := ∑ i : Fin (p+2), (-1 : ℤ)^i.val • a (face i s)
  map_add' a c := by ext s : 1; simp [smul_add,Finset.sum_add_distrib]
  map_smul' r a := by
    funext s
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem alt_alt (p : ℕ) (a : Values b p) : alt b (p+1) (alt b p a) = 0 := by
  let Z := Total (ContinuousMap.id Y) b
  let L : P202Specs.SingularChains.Chains ℤ Z p →ₗ[ℤ] groupRing b :=
    Finsupp.llift _ ℤ ℤ _ a
  funext s
  have hh := LinearMap.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ Z p)
    (Finsupp.single s 1)
  have eq := congrArg L hh
  simp only [LinearMap.comp_apply,P202.SingularChains.boundary_single,map_sum,
    map_zsmul,LinearMap.zero_apply,map_zero] at eq
  simpa [L, Finsupp.llift_apply, alt] using eq

def admissible (p : ℕ) : Submodule (groupRing b) (Values b p) where
  carrier := {a |
    (∀ s, (∀ t, (simplexEquiv (Total (ContinuousMap.id Y) b) p s t).val.1 ∈ W) → a s = 0) ∧
    ∀ s t (g : Pi1 Y b), (∀ r, simplexEquiv (Total (ContinuousMap.id Y) b) p t r =
      move (f := ContinuousMap.id Y) g (simplexEquiv (Total (ContinuousMap.id Y) b) p s r)) →
        a t = a s * MonoidAlgebra.single g⁻¹ 1}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    rintro a c ⟨ha,da⟩ ⟨hc,dc⟩
    exact ⟨fun s h => by simp [ha s h,hc s h],
      fun s t g h => by simp only [Pi.add_apply,da s t g h,dc s t g h,add_mul]⟩
  smul_mem' := by
    rintro r a ⟨ha,da⟩
    exact ⟨fun s h => by simp [ha s h],
      fun s t g h => by simp only [Pi.smul_apply,da s t g h,smul_eq_mul,mul_assoc]⟩

theorem alt_mem {p : ℕ} {a : Values b p} (ha : a ∈ admissible b W p) :
    alt b p a ∈ admissible b W (p+1) := by
  constructor
  · intro s hs
    simp only [alt,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_eq_zero
    intro i _
    rw [ha.1 (face i s) (fun t => hs (faceInclusion i t)),smul_zero]
  intro s t g h
  simp only [alt,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha.2 (face i s) (face i t) g (fun r => h (faceInclusion i r)),smul_mul_assoc]

/-- Degree i has only its p = n-i component. At i=0 use cocycles. -/
def term (i : ℤ) : Submodule (groupRing b) (∀ p, Values b p) where
  carrier := {a | ∀ p, a p ∈ admissible b W p ∧
    ((p : ℤ) + i ≠ n ∨ n < p → a p = 0) ∧ (p = n → alt b p (a p) = 0)}
  zero_mem' p := ⟨(admissible b W p).zero_mem,fun _ => rfl,fun _ => map_zero _⟩
  add_mem' := by
    intro a c ha hc p
    exact ⟨(admissible b W p).add_mem (ha p).1 (hc p).1,
      fun h => by simp [(ha p).2.1 h,(hc p).2.1 h],
      fun h => by simp [(ha p).2.2 h,(hc p).2.2 h]⟩
  smul_mem' := by
    intro r a ha p
    exact ⟨(admissible b W p).smul_mem r (ha p).1,fun h => by simp [(ha p).2.1 h],
      fun h => by simp [(ha p).2.2 h]⟩

def diff (i : ℤ) : term b W n (i+1) →ₗ[groupRing b] term b W n i where
  toFun a := ⟨fun p => match p with
    | 0 => 0
    | k+1 => (-1 : ℤ)^(k+1) • alt b k (a.val k), by
      rintro (_|k)
      · exact ⟨(admissible b W 0).zero_mem,fun _ => rfl,fun _ => map_zero _⟩
      refine ⟨zsmul_mem (alt_mem b W (a.property k).1) _,?_,?_⟩
      · intro h
        by_cases e : k = n
        · simp [(a.property k).2.2 e]
        simp [(a.property k).2.1 (by omega)]
      · intro _
        simp only [map_zsmul,alt_alt,smul_zero]⟩
  map_add' a c := by
    apply Subtype.ext
    funext p
    cases p <;> simp [smul_add]
  map_smul' r a := by
    apply Subtype.ext
    funext p
    cases p
    · simp
    · simp only [SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
      exact smul_comm _ _ _

abbrev E (i : ℤ) := ↥(term b W n i)

def front : Front b W n (E := E b W n) (diff b W n) where
  val p _ _ s := { toFun := fun x => x.val p s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rel p _ _ s h := LinearMap.ext fun x => (x.property p).1.1 s h
  deck p _ _ s t g h x := (x.property p).1.2 s t g h
  comm _ _ _ _ _ := rfl
  closed s x := congrFun ((x.property n).2.2 rfl) s

variable {b W n} {i : ℤ} {p : ℕ}

theorem component_ext (h : (p : ℤ) + i = n) {x y : E b W n i}
    (e : x.val p = y.val p) : x = y := by
  apply Subtype.ext
  funext r
  by_cases hr : r = p
  · subst r; exact e
  exact ((x.property r).2.1 (by omega)).trans ((y.property r).2.1 (by omega)).symm

theorem outside (x : E b W n i) (h : i < 0 ∨ (n : ℤ) < i) : x = 0 := by
  apply Subtype.ext
  funext r
  exact (x.property r).2.1 (by omega)

theorem sign_twice {A : Type u} [AddCommGroup A] (k : ℕ) (x : A) :
    (-1 : ℤ)^k • (-1 : ℤ)^k • x = x := by
  rw [smul_smul,← mul_pow]
  simp

theorem closed_iff (x : E b W n (i+1)) (h : (p : ℤ) + (i+1) = n) :
    diff b W n i x = 0 ↔ alt b p (x.val p) = 0 := by
  constructor
  · intro he
    have he' : (-1 : ℤ)^(p+1) • alt b p (x.val p) = 0 :=
      congrArg (fun t : E b W n i => t.val (p+1)) he
    rw [← sign_twice (p+1) (alt b p _),he',smul_zero]
  · intro he
    apply component_ext (p := p+1) (by omega)
    change (-1 : ℤ)^(p+1) • alt b p (x.val p) = 0
    rw [he,smul_zero]

theorem diff_diff (x : E b W n (i+1+1)) :
    diff b W n i (diff b W n (i+1) x) = 0 := by
  apply Subtype.ext
  funext r
  match r with
  | 0 => rfl
  | 1 => exact (congrArg (fun z => (-1 : ℤ)^1 • z) (map_zero (alt b 0))).trans (smul_zero _)
  | r+2 =>
    change (-1 : ℤ)^(r+2) • alt b (r+1) ((-1 : ℤ)^(r+1) • alt b r (x.val r)) = 0
    rw [map_zsmul,alt_alt,smul_zero,smul_zero]

theorem realize (h : (p : ℤ) + i = n) (hi : 0 ≤ i) {a : Values b p}
    (ha : a ∈ admissible b W p) (hc : p = n → alt b p a = 0) :
    ∃ x : E b W n i, x.val p = a := by
  classical
  let v : ∀ k, Values b k := Pi.single p a
  refine ⟨⟨v,?_⟩,Pi.single_eq_same _ _⟩
  intro k
  by_cases hk : k = p
  · subst k
    rw [show v p = a from Pi.single_eq_same _ _]
    exact ⟨ha,fun h' => by omega,hc⟩
  rw [show v k = 0 from Pi.single_eq_of_ne hk a]
  exact ⟨(admissible b W k).zero_mem,fun _ => rfl,fun _ => map_zero _⟩

theorem fill {x : E b W n i} (h : (p : ℤ) + 1 + i = n) (hi : 0 ≤ i)
    {a : Values b p} (ha : a ∈ admissible b W p) (he : alt b p a = x.val (p+1)) :
    ∃ y, diff b W n i y = x := by
  obtain ⟨y,hy⟩ := realize (i := i+1) (n := n) (by omega : (p : ℤ)+(i+1)=n)
    (by omega) (zsmul_mem ha ((-1 : ℤ)^(p+1))) (fun _ => by omega)
  refine ⟨y,component_ext (p := p+1) (by omega) ?_⟩
  change (-1 : ℤ)^(p+1) • alt b p (y.val p) = _
  rw [hy,map_zsmul,he,sign_twice]

section Formula
variable {X : TopCat.{u}} [CWStructure X] {f : C(X,Y)} {U : Subcomplex X}
    {ω : ∀ k, DiskOrientation.{u} k} {l : Choices f b U}
    [CWStructure (DeckSpec.Space f b)] (P : Frame f b U ω l)
    {C : Chains (Pi1 Y b)} (a : Enumeration P C)
    (W : Set Y) (c : P202Specs.SingularChains.Chains ℤ X n)
    (s : Simplex X n → Simplex (Total f b) n)
    (t : Simplex X n → Lifted b n)

def back {p q : ℕ} (e : p+q=n) (r : Simplex X n) : C.V q :=
  fun j => Framed.down P q (Singular.π (Total f b) P.B.carrier q
    (Finsupp.single (interval (s r) p q e.le) 1)) (a.index q j)

def capPart {p q : ℕ} (e : p+q=n) : E b W n q →ₗ[groupRing b] C.V q where
  toFun x j := c.sum fun r m =>
    m • (x.val p (interval (t r) 0 p (by omega)) * back P a s e r j)
  map_add' x y := by
    funext j
    simp only [Submodule.coe_add,Pi.add_apply,add_mul,smul_add,Finsupp.sum,Finset.sum_add_distrib]
  map_smul' g x := by
    funext j
    simp only [SetLike.val_smul,Pi.smul_apply,RingHom.id_apply,Finsupp.sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc,smul_comm (c r)]

def capMap : ∀ i : ℤ, E b W n i →ₗ[groupRing b] C.V i
  | .ofNat q => if h : q ≤ n then capPart P a W c s t (p := n-q) (q := q) (by omega) else 0
  | .negSucc _ => 0

theorem capMap_eq {p q : ℕ} (e : p+q=n) :
    capMap P a W c s t q = capPart P a W c s t e := by
  have h : q ≤ n := by omega
  change capMap P a W c s t (.ofNat q) = _
  rw [capMap,dite_eq_left h]
  congr 1
  omega

theorem capMap_high (i : ℤ) (h : (n : ℤ) < i) : capMap P a W c s t i = 0 := by
  cases i with
  | negSucc => omega
  | ofNat q => change (n : ℤ) < (q : ℤ) at h; rw [capMap,dite_eq_right (by omega)]

theorem capFormula
    (hs : ∀ r y, (simplexEquiv (Total f b) n (s r) y).val.1 = simplexEquiv X n r y)
    (ht : ∀ r y, (simplexEquiv (Total (ContinuousMap.id Y) b) n (t r) y).val.2 =
      (simplexEquiv (Total f b) n (s r) y).val.2) :
    (front b W n).formula (X := X) P a c (capMap P a W c s t) := by
  refine ⟨s,t,hs,ht,capMap_high P a W c s t,?_⟩
  intro p q e x j
  rw [capMap_eq P a W c s t e]
  rfl

end Formula
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

variable [CWStructure Y] [ConnectedSpace Y]
theorem cover (b : Y) : Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) := by
  obtain ⟨hl,hp,hs⟩ := HCellCover.localConditions Y
  exact (HCover.universalCover.{u,u} Y hs b).1

theorem transport_path {y z : Y} (q : PathClass b y) (d : Path y z)
    (l : C(unitInterval,HCover.Spec.Total b)) (hl : ∀ t, endpoint ⊥ (l t) = d t)
    (h0 : l 0 = mkClass ⊥ q) :
    l 1 = mkClass ⊥ (q.trans (.mk d)) := by
  obtain ⟨hloc,hp,hs⟩ := HCellCover.localConditions Y
  obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let H : Subgroup (Pi1 Y b) := ⊥
  let L : Path (basepoint H) (l 0) :=
    ⟨⟨prefixClasses H a,SubgroupCoverConstruction.prefixClasses_continuous H hs a⟩,
      SubgroupCoverConstruction.prefixClasses_zero H a,
      (SubgroupCoverConstruction.prefixClasses_one H a).trans h0.symm⟩
  let R : Path (l 0) (l 1) := ⟨l,rfl,rfl⟩
  have he : endpoint H ∘ (L.trans R) = endpoint H ∘ prefixClasses H (a.trans d) := by
    funext t
    change endpoint H ((L.trans R) t) = (a.trans d) t
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    · exact hl _
  have h := (covering_to_library (cover b)).eq_of_comp_eq (L.trans R).continuous
    (SubgroupCoverConstruction.prefixClasses_continuous H hs (a.trans d)) he 0
    ((L.trans R).source.trans (SubgroupCoverConstruction.prefixClasses_zero H (a.trans d)).symm)
  exact (L.trans R).target.symm.trans ((congrFun h 1).trans
    (SubgroupCoverConstruction.prefixClasses_one H (a.trans d)))

omit [CWStructure Y] [ConnectedSpace Y] in
def Labels (s : Simplex Y p) (u : Lifted b p) (q : PathClass b (point s)) : Prop :=
  (∀ x, (simplexEquiv (CapSectionSpec.Total (ContinuousMap.id Y) b) p u x).val.1 =
    simplexEquiv Y p s x) ∧ (point u).val.2 = mkClass ⊥ q

open scoped Simplicial
theorem Labels.restrict {s : Simplex Y p} {u : Lifted b p} {q : PathClass b (point s)}
    (h : Labels s u q) {k : ℕ} (i : ⦋k⦌ ⟶ ⦋p⦌) :
    Labels (restrictFace s i) (restrictFace u i) (q.trans (intoFace s i)) := by
  let γ := PathConnectedSpace.somePath (Convexity.StdSimplex.single (0 : Fin (p+1)))
    ((SimplexCategory.toTop₀.map i).hom (.single 0))
  let l : C(unitInterval,HCover.Spec.Total b) := ⟨fun t =>
    (simplexEquiv (CapSectionSpec.Total (ContinuousMap.id Y) b) p u (γ t)).val.2,
    continuous_snd.comp (continuous_subtype_val.comp
      ((simplexEquiv _ p u).continuous.comp γ.continuous))⟩
  have e (t) : endpoint ⊥ (l t) = (γ.map (simplexEquiv Y p s).continuous) t :=
    (simplexEquiv (CapSectionSpec.Total (ContinuousMap.id Y) b) p u (γ t)).property.symm.trans
      (h.1 (γ t))
  have h0 : l 0 = mkClass ⊥ q := by simpa [l,γ.source] using h.2
  refine ⟨fun x => h.1 ((SimplexCategory.toTop₀.map i).hom x),?_⟩
  have eq := transport_path q (γ.map (simplexEquiv Y p s).continuous) l e h0
  simp only [l,ContinuousMap.coe_mk,γ.target] at eq
  exact eq

abbrev Z (b : Y) := CapSectionSpec.Total (ContinuousMap.id Y) b
def shift (g : Pi1 Y b) (u : Lifted b p) : Lifted b p :=
  (simplexEquiv (Z b) p).symm ⟨fun x => move g (simplexEquiv (Z b) p u x),by
    have hc := continuous_subtype_val.comp (simplexEquiv (Z b) p u).continuous
    exact Continuous.subtype_mk ((continuous_fst.comp hc).prodMk
      ((HCover.continuous_prepend g).comp (continuous_snd.comp hc))) _⟩

omit [CWStructure Y] [ConnectedSpace Y] in
theorem shift_apply (g : Pi1 Y b) (u : Lifted b p) x :
    simplexEquiv (Z b) p (shift g u) x = move g (simplexEquiv (Z b) p u x) := by
  simp [shift]

omit [CWStructure Y] [ConnectedSpace Y] in
theorem Labels.shifted {s : Simplex Y p} {u : Lifted b p} {q : PathClass b (point s)}
    (h : Labels s u q) (g : Pi1 Y b) :
    Labels s (shift g u) ((pathClass g).trans q) := by
  constructor
  · intro x
    change (simplexEquiv (Z b) p (shift g u) x).val.1 = _
    rw [shift_apply]
    exact h.1 x
  change (simplexEquiv (Z b) p (shift g u) (.single 0)).val.2 = _
  rw [shift_apply]
  change prepend g (point u).val.2 = _
  rw [h.2,HCover.prependClass]

theorem Labels.unique {s : Simplex Y p} {u v : Lifted b p} {q : PathClass b (point s)}
    (h : Labels s u q) (k : Labels s v q) : u = v := by
  let L (w : Lifted b p) := fun x => (simplexEquiv (Z b) p w x).val.2
  have hc (w) : Continuous (L w) :=
    continuous_snd.comp (continuous_subtype_val.comp (simplexEquiv (Z b) p w).continuous)
  have eq : L u = L v := (covering_to_library (cover b)).eq_of_comp_eq (hc u) (hc v)
    (funext fun x => (simplexEquiv (Z b) p u x).property.symm.trans
      (((h.1 x).trans (k.1 x).symm).trans (simplexEquiv (Z b) p v x).property))
    (.single 0) (h.2.trans k.2.symm)
  apply (simplexEquiv (Z b) p).injective
  exact ContinuousMap.ext fun x => Subtype.ext (Prod.ext ((h.1 x).trans (k.1 x).symm)
    (congrFun eq x))

theorem existsLabel (s : Simplex Y p) (q : PathClass b (point s)) :
    ∃ u : Lifted b p, Labels s u q := by
  obtain ⟨l,hl⟩ := simplexLift (covering_to_library (cover b)) (cover b).1 (simplexEquiv Y p s)
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (l (.single 0)) (mkClass ⊥ q) (hl _)
  let u : C(Param p,Z b) := ⟨fun x => ⟨(simplexEquiv Y p s x,prepend g (l x)),(hl x).symm⟩,
    Continuous.subtype_mk ((simplexEquiv Y p s).continuous.prodMk
      ((HCover.continuous_prepend g).comp l.continuous)) _⟩
  refine ⟨(simplexEquiv (Z b) p).symm u,?_,?_⟩
  · intro x
    rw [Equiv.apply_symm_apply]
    rfl
  unfold point
  rw [Equiv.apply_symm_apply]
  exact hg

omit [CWStructure Y] [ConnectedSpace Y] in
theorem labelOf (u : Lifted b p) :
    ∃ (s : Simplex Y p) (q : PathClass b (point s)), Labels s u q := by
  let s := (simplexEquiv Y p).symm ⟨fun x => (simplexEquiv (Z b) p u x).val.1,
    continuous_fst.comp (continuous_subtype_val.comp (simplexEquiv (Z b) p u).continuous)⟩
  have hs (x) : (simplexEquiv (Z b) p u x).val.1 = simplexEquiv Y p s x := by simp [s]
  have he : endpoint ⊥ (point u).val.2 = point s := (point u).property.symm.trans (hs _)
  suffices ∀ (y : Y), endpoint ⊥ (point u).val.2 = y →
      ∃ q : PathClass b y, (point u).val.2 = mkClass ⊥ q by
    obtain ⟨q,hq⟩ := this _ he
    exact ⟨s,q,hs,hq⟩
  rintro _ rfl
  exact ⟨(point u).val.2.2.out,congrArg (Sigma.mk _) (Quotient.out_eq _).symm⟩

open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans trans_refl refl_trans)
def torsor {y : Y} (q : PathClass b y) : Pi1 Y b ≃ PathClass b y where
  toFun g := (pathClass g).trans q
  invFun t := ofClass (t.trans q.symm)
  left_inv g := by dsimp only; rw [trans_assoc,trans_symm,trans_refl]; rfl
  right_inv t := by
    change (t.trans q.symm).trans q = t
    rw [trans_assoc,symm_trans,trans_refl]

/-- The g coefficient at a chosen lift is the local coefficient at the path
obtained by prepending g. Changing the lift therefore acts on the right by
the inverse, leaving the left module action free for the chain maps. -/
def Corresponds (v : Values b p) (a : Co (regular b) p) : Prop :=
  ∀ (s : Simplex Y p) (u : Lifted b p) (q : PathClass b (point s)), Labels s u q →
    ∀ g : Pi1 Y b, (v u).coeff g = a s ((pathClass g).trans q)

variable {W : Set Y} {a : Co (regular b) p} {v : Values b p}

omit [CWStructure Y] [ConnectedSpace Y] in
theorem Corresponds.ext {w : Values b p} (h : Corresponds v a) (k : Corresponds w a) :
    v = w := by
  funext u
  obtain ⟨s,q,hq⟩ := labelOf u
  ext g
  exact (h s u q hq g).trans (k s u q hq g).symm

omit [CWStructure Y] [ConnectedSpace Y] in
theorem Corresponds.admissible_of (h : Corresponds v a) (ha : vanishes (regular b) W a) :
    v ∈ admissible b W p := by
  constructor
  · intro u hu
    obtain ⟨s,q,hq⟩ := labelOf u
    have hz := ha s (fun x => (hq.1 x) ▸ hu x)
    ext g
    rw [h s u q hq,hz]
    rfl
  intro u t g ht
  obtain ⟨s,q,hq⟩ := labelOf u
  have kt : Labels s t ((pathClass g).trans q) := by
    constructor
    · intro x
      rw [ht]
      exact hq.1 x
    unfold point
    rw [ht]
    change prepend g (point u).val.2 = _
    rw [hq.2,HCover.prependClass]
  ext j
  rw [h s t _ kt,MonoidAlgebra.coeff_mul_single_apply,mul_one,inv_inv,h s u q hq,← trans_assoc]
  rfl

omit [CWStructure Y] [ConnectedSpace Y] in
theorem encode (a : Co (regular b) p) : ∃ v : Values b p, Corresponds v a := by
  choose s q h using fun u : Lifted b p => labelOf u
  refine ⟨fun u => MonoidAlgebra.coeffAddEquiv.symm
    (Finsupp.domCongr (torsor (q u)).symm (a (s u))),?_⟩
  intro r u t ht g
  have es : r = s u := (simplexEquiv Y p).injective (ContinuousMap.ext
    fun x => (ht.1 x).symm.trans ((h u).1 x))
  subst r
  have et := HCover.class_injective (ht.2.symm.trans (h u).2)
  subst t
  rw [← MonoidAlgebra.coeffAddEquiv_apply,AddEquiv.apply_symm_apply,
    Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  rfl

theorem decode (hv : v ∈ admissible b W p) :
    ∃ a : Co (regular b) p, vanishes (regular b) W a ∧ Corresponds v a := by
  obtain ⟨_,hp,_⟩ := HCellCover.localConditions Y
  let q := fun s : Simplex Y p => Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath b (point s))
  choose u h using fun s => existsLabel s (q s)
  refine ⟨fun s => Finsupp.domCongr (torsor (q s)) (v (u s)).coeff,?_,?_⟩
  · intro s hs
    have hz := hv.1 (u s) (fun x => ((h s).1 x).symm ▸ hs x)
    dsimp only
    rw [hz,MonoidAlgebra.coeff_zero,map_zero]
  intro s t r hr g
  obtain ⟨k,hk⟩ := (torsor (q s)).surjective r
  subst r
  have et := hr.unique ((h s).shifted k)
  subst t
  dsimp only
  rw [hv.2 _ _ k (shift_apply k (u s)),MonoidAlgebra.coeff_mul_single_apply,
    mul_one,inv_inv,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  have e : (pathClass g).trans (torsor (q s) k) = torsor (q s) (g*k) :=
    (trans_assoc (pathClass g) (pathClass k) (q s)).symm
  rw [e,Equiv.symm_apply_apply]

theorem Corresponds.delta (h : Corresponds v a) :
    Corresponds (alt b p v) (PDSpec.delta (regular b) p a) := by
  intro s u q hq g
  let L : groupRing b →+ ℤ :=
    (Finsupp.applyAddHom g).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  let R : (PathClass b (point s) →₀ ℤ) →+ ℤ :=
    Finsupp.applyAddHom ((pathClass g).trans q)
  change L (∑ i : Fin (p+2), (-1 : ℤ)^i.val • v (face i u)) =
    R (∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      ((regular b).transport (intoFace s (SimplexCategory.δ i))).symm (a (face i s)))
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul]
  apply congrArg
  change (v (face i u)).coeff g =
    ((Finsupp.domCongr (appendPath b (intoFace s (SimplexCategory.δ i)))).symm
      (a (face i s))) ((pathClass g).trans q)
  rw [Finsupp.domCongr_symm,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  have hh := h _ _ _ (hq.restrict (SimplexCategory.δ i)) g
  rw [← trans_assoc] at hh
  exact hh

theorem Corresponds.zero_iff (h : Corresponds v a) : v = 0 ↔ a = 0 := by
  constructor
  · intro hz
    subst v
    funext s
    ext q
    obtain ⟨u,hu⟩ := existsLabel s q
    have he := h s u q hu 1
    change 0 = a s ((Path.Homotopic.Quotient.refl b).trans q) at he
    rw [refl_trans] at he
    exact he.symm
  · intro hz
    subst a
    exact h.ext (fun _ _ _ _ _ => rfl)

variable {n : ℕ} {i : ℤ}

theorem fromCycle {x : E b W n (i+1)} (he : (p : ℤ) + (i+1) = n)
    (hc : diff b W n i x = 0) :
    ∃ a : Co (regular b) p, cocycle (regular b) W a ∧ Corresponds (x.val p) a := by
  obtain ⟨a,ha,h⟩ := decode (x.property p).1
  exact ⟨a,⟨ha,h.delta.zero_iff.mp ((closed_iff x he).mp hc)⟩,h⟩

theorem toCycle (he : (p : ℤ) + (i+1) = n) (hi : 0 ≤ i+1)
    (ha : cocycle (regular b) W a) :
    ∃ x : E b W n (i+1), diff b W n i x = 0 ∧ Corresponds (x.val p) a := by
  obtain ⟨v,hv⟩ := encode a
  have hz := hv.delta.zero_iff.mpr ha.2
  obtain ⟨x,hx⟩ := realize he hi (hv.admissible_of ha.1) (fun _ => hz)
  refine ⟨x,(closed_iff x he).mpr ?_,?_⟩ <;> rw [hx]
  · exact hz
  · exact hv

theorem fromCoboundary {x : E b W n i} (he : (p : ℤ) + i = n) (hi : 0 ≤ i)
    (h : Corresponds (x.val p) a) (hc : cobounds (regular b) W p a) :
    ∃ y, diff b W n i y = x := by
  cases p with
  | zero =>
    have hz := h.zero_iff.mpr hc
    exact ⟨0,by rw [map_zero]; exact component_ext he hz.symm⟩
  | succ k =>
    obtain ⟨c,hc,hd⟩ := hc
    obtain ⟨v,hv⟩ := encode c
    subst a
    exact fill (by omega) hi (hv.admissible_of hc) (hv.delta.ext h)
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

open scoped Classical
variable [CWStructure Y] [ConnectedSpace Y]
def labelled (s : Simplex Y p) (q : PathClass b (point s)) : Lifted b p :=
  (existsLabel s q).choose

theorem labelled_spec (s : Simplex Y p) (q : PathClass b (point s)) :
    Labels s (labelled s q) q := (existsLabel s q).choose_spec

/-- Expand each path coefficient as a simplex on the cover, with its
lift fixed by the path at vertex zero. -/
def upstairs (b : Y) (p : ℕ) :
    Cn (regular b) p →ₗ[ℤ] P202Specs.SingularChains.Chains ℤ (Z b) p :=
  DirectSum.toModule ℤ _ _ fun s => Finsupp.lmapDomain ℤ ℤ (labelled (b := b) s)

abbrev cell (s : Simplex Y p) (q : PathClass b (point s)) (m : ℤ) : Cn (regular b) p :=
  insertCoeff (regular b) (@point Y p) s (Finsupp.single q m)

theorem upstairs_cell (s : Simplex Y p) (q : PathClass b (point s)) (m : ℤ) :
    upstairs b p (cell s q m) = Finsupp.single (labelled s q) m := by
  unfold cell upstairs insertCoeff
  rw [DirectSum.toModule_lof,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

omit [CWStructure Y] [ConnectedSpace Y] in
theorem fibreInduction {M : Cn (regular b) p → Prop}
    (hz : M 0) (ha : ∀ x y, M x → M y → M (x+y))
    (hc : ∀ s q m, M (cell s q m)) (x : Cn (regular b) p) : M x := by
  induction x using DirectSum.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | of s x =>
    change M (insertCoeff (regular b) (@point Y p) s x)
    change PathClass b (point s) →₀ ℤ at x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact hz
    | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
    | single q m => exact hc s q m

theorem upstairs_coeff {s : Simplex Y p} {u : Lifted b p} {q : PathClass b (point s)}
    (h : Labels s u q) (x : Cn (regular b) p) : upstairs b p x u = x s q := by
  induction x using fibreInduction with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hc r t m =>
    rw [upstairs_cell]
    change _ = (DirectSum.of (fun j : Simplex Y p => (regular b).F (point j))
      r (Finsupp.single t m) s) q
    by_cases e : s = r
    · subst r
      rw [DirectSum.of_eq_same]
      by_cases eq : q = t
      · subst t; rw [h.unique (labelled_spec s q)]; simp
      have ne : u ≠ labelled s t := by
        intro hu
        subst u
        exact eq (HCover.class_injective (h.2.symm.trans (labelled_spec s t).2))
      rw [Finsupp.single_eq_of_ne ne,Finsupp.single_eq_of_ne eq]
    have ne : u ≠ labelled r t := by
      intro hu
      subst u
      exact e ((simplexEquiv Y p).injective (ContinuousMap.ext fun z =>
        (h.1 z).symm.trans ((labelled_spec r t).1 z)))
    rw [Finsupp.single_eq_of_ne ne,DirectSum.of_eq_of_ne _ _ _ e]
    rfl

theorem upstairs_surj (b : Y) (p : ℕ) : Function.Surjective (upstairs b p) := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    exact ⟨a+d,map_add _ _ _⟩
  | single u m =>
    obtain ⟨s,q,h⟩ := labelOf u
    exact ⟨cell s q m,by rw [upstairs_cell, h.unique (labelled_spec s q)]⟩

theorem upstairs_d (b : Y) (p : ℕ) (x : Cn (regular b) (p+1)) :
    upstairs b p (PDSpec.d (regular b) p x) = boundary ℤ ℤ (Z b) p (upstairs b (p+1) x) := by
  induction x using fibreInduction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hc s q m =>
    rw [upstairs_cell,P202.SingularChains.boundary_single]
    unfold cell PDSpec.d insertCoeff
    rw [DirectSum.toModule_lof,LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,map_zsmul,LinearMap.comp_apply]
    let d := intoFace s (SimplexCategory.δ i)
    change _ • upstairs b p (insertCoeff (regular b) (@point Y p) (face i s)
        (Finsupp.domCongr (appendPath b d) (Finsupp.single q m))) = _
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    change _ • upstairs b p (cell (face i s) (q.trans d) m) = _
    rw [upstairs_cell]
    have e : labelled (face i s) (q.trans d) = face i (labelled s q) :=
      (labelled_spec _ _).unique ((labelled_spec s q).restrict (SimplexCategory.δ i))
    rw [e]

open P202Specs.RelativeSingularChains (Outside InSubspace)
omit [CWStructure Y] [ConnectedSpace Y] in
theorem proj_zero {T : TopCat.{u}} {A : Set T} (c : P202Specs.SingularChains.Chains ℤ T p) :
    Singular.π T A p c = 0 ↔ ∀ s, ¬ inside A s → c s = 0 := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨T,A⟩ p
  have hh : e (Singular.π T A p c) = _ := he c
  rw [← e.injective.eq_iff,hh,map_zero]
  constructor
  · intro h s hs
    exact congrArg (fun z : Outside ⟨T,A⟩ p →₀ ℤ => z ⟨s,hs⟩) h
  · intro h
    ext s
    exact h s.val s.property

def full (b : Y) (B : Set Y) : Set (Z b) := DeckSpec.projection (ContinuousMap.id Y) b ⁻¹' B

def relative (b : Y) (B : Set Y) (p : ℕ) :
    Cn (regular b) p →ₗ[ℤ] Singular.Rel (Z b) (full b B) p :=
  Singular.π (Z b) (full b B) p ∘ₗ upstairs b p

theorem relative_zero (B : Set Y) (x : Cn (regular b) p) :
    relative b B p x = 0 ↔ supported (regular b) B x := by
  rw [relative,LinearMap.comp_apply,proj_zero]
  constructor
  · intro h s hs
    ext q
    rw [← upstairs_coeff (labelled_spec s q)]
    apply h
    intro hin
    exact hs (fun r => (labelled_spec s q).1 r ▸
      (show (simplexEquiv (Z b) p (labelled s q) r).val.1 ∈ B from hin r))
  · intro h u hu
    obtain ⟨s,q,hq⟩ := labelOf u
    rw [upstairs_coeff hq,h s (fun hi => hu (fun r => show
      (simplexEquiv (Z b) p u r).val.1 ∈ B from (hq.1 r).symm ▸ hi r))]
    rfl

theorem relative_surj (b : Y) (B : Set Y) (p : ℕ) : Function.Surjective (relative b B p) := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨Z b,full b B⟩ p
  intro z
  obtain ⟨c,hc⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ
    ⟨Z b,full b B⟩ p (e z)
  obtain ⟨x,rfl⟩ := upstairs_surj b p c
  exact ⟨x,e.injective ((he _).trans hc)⟩

theorem relative_d (B : Set Y) (x : Cn (regular b) (p+1)) :
    Singular.diff (Z b) (full b B) p (relative b B (p+1) x) =
      relative b B p (PDSpec.d (regular b) p x) := by
  rw [relative,relative,LinearMap.comp_apply,LinearMap.comp_apply,upstairs_d]
  exact congrArg (fun g => g (upstairs b (p+1) x))
    ((P202Specs.RelativeSingularChains.projection (P202Specs.SingularChains.chainFunctor ℤ ℤ)
      ⟨Z b,full b B⟩).comm (p+1) p)

variable {n q : ℕ}
open Path.Homotopic.Quotient (trans_assoc)
theorem cap_single {a : Co (regular b) p} {v : Values b p} (h : Corresponds v a)
    (e : p+q=n) {s : Simplex Y n} {u : Lifted b n} {r : PathClass b (point s)}
    (hu : Labels s u r) :
    cap (regular b) e a (Finsupp.single s 1) =
      insertCoeff (regular b) (@point Y q) (interval s p q e.le)
        (Finsupp.domCongr (torsor (r.trans (intoFace s (intervalInclusion p q n e.le))))
          (v (interval u 0 p (by omega))).coeff) := by
  simp only [cap,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,
    zero_smul,one_smul]
  apply congrArg
  let d := intoFace s (intervalInclusion p q n e.le)
  let f := intoFace s (intervalInclusion 0 p n (by omega))
  change Finsupp.domCongr (appendPath b d)
      ((Finsupp.domCongr (appendPath b f)).symm (a (interval s 0 p (by omega)))) = _
  ext y
  obtain ⟨g,rfl⟩ := (torsor (r.trans d)).surjective y
  simp only [Finsupp.domCongr_symm,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,
    Equiv.symm_symm]
  have he := h _ _ _ (hu.restrict (intervalInclusion 0 p n (by omega))) g
  have key : (appendPath b d).symm (torsor (r.trans d) g) = (pathClass g).trans r := by
    apply (appendPath b d).injective
    rw [Equiv.apply_symm_apply]
    exact (trans_assoc (pathClass g) r d).symm
  rw [key,show (torsor (r.trans d)).symm (torsor (r.trans d) g) = g from Equiv.symm_apply_apply _ _]
  rw [← trans_assoc] at he
  exact he.symm

theorem eval_insert {s : Simplex Y p} {u : Lifted b p} {r : PathClass b (point s)}
    (hu : Labels s u r) (v : groupRing b)
    (L : P202Specs.SingularChains.Chains ℤ (Z b) p →ₗ[ℤ] groupRing b)
    (hL : ∀ g : Pi1 Y b, L (Finsupp.single (shift g u) 1) =
      unitG b g * L (Finsupp.single u 1)) :
    L (upstairs b p (insertCoeff (regular b) (@point Y p) s
      (Finsupp.domCongr (torsor r) v.coeff))) = v * L (Finsupp.single u 1) := by
  let T : groupRing b →+ groupRing b :=
    L.toAddMonoidHom.comp ((upstairs b p).toAddMonoidHom.comp
      ((insertCoeff (regular b) (@point Y p) s).toAddMonoidHom.comp
        ((Finsupp.domCongr (torsor r)).toAddMonoidHom.comp
          MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)))
  change T v = _
  induction v using MonoidAlgebra.induction_on with
  | add x y hx hy => rw [map_add,hx,hy,add_mul]
  | smul z x hx => rw [map_zsmul,hx,smul_mul_assoc]
  | of g =>
    change L (upstairs b p (insertCoeff (regular b) (@point Y p) s
      (Finsupp.domCongr (torsor r) (MonoidAlgebra.single g (1 : ℤ)).coeff))) = _
    rw [MonoidAlgebra.coeff_single,Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    change L (upstairs b p (cell s (torsor r g) 1)) = _
    rw [upstairs_cell, (labelled_spec s (torsor r g)).unique (hu.shifted g)]
    exact hL g

theorem eval_cap {a : Co (regular b) p} {v : Values b p} (h : Corresponds v a)
    (e : p+q=n) (c : P202Specs.SingularChains.Chains ℤ Y n)
    (s : Simplex Y n → Lifted b n)
    (hs : ∀ r y, (simplexEquiv (Z b) n (s r) y).val.1 = simplexEquiv Y n r y)
    (L : P202Specs.SingularChains.Chains ℤ (Z b) q →ₗ[ℤ] groupRing b)
    (hL : ∀ (u : Lifted b q) (g : Pi1 Y b), L (Finsupp.single (shift g u) 1) =
      unitG b g * L (Finsupp.single u 1)) :
    L (upstairs b q (cap (regular b) e a c)) =
      c.sum fun r m => m • (v (interval (s r) 0 p (by omega)) *
        L (Finsupp.single (interval (s r) p q e.le) 1)) := by
  have hh : c = c.sum (fun r m => m • Finsupp.single r (1 : ℤ)) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.sum_single]
  conv_lhs => rw [hh]
  simp only [Finsupp.sum,map_sum,map_zsmul]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨t,l,hl⟩ := labelOf (s r)
  have et : t = r := (simplexEquiv Y n).injective (ContinuousMap.ext
    fun x => (hl.1 x).symm.trans (hs r x))
  subst t
  rw [cap_single h e hl]
  exact congrArg (fun z => c r • z) (eval_insert (hl.restrict (intervalInclusion p q n e.le))
    _ L (hL _))

section Ordinary
open HomologicalComplex
variable {S T : ChainComplex (ModuleCat.{u} ℤ) ℕ}
def closedAt (S : ChainComplex (ModuleCat.{u} ℤ) ℕ) (j : ℕ) (x : S.X j) :=
  S.d j (j-1) x = 0

theorem closed_map (f : S ⟶ T) (x : S.X q) (h : closedAt S q x) :
    closedAt T q (f.f q x) := by
  change T.d q (q-1) (f.f q x) = 0
  have e := congrArg (fun k => k x) (f.comm q (q-1)).symm
  change f.f _ (S.d _ _ x) = T.d _ _ (f.f _ x) at e
  unfold closedAt at h
  rw [← e,h,map_zero]

theorem retractCycle (f : S ⟶ S) (h : Homotopy f (𝟙 S)) (x : S.X q)
    (hx : closedAt S q x) : ∃ z, f.f q x = S.d (q+1) q z + x := by
  refine ⟨h.hom q (q+1) x,?_⟩
  have he := h.comm q
  rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (q+1) q from rfl)] at he
  rw [he]
  change h.hom (q-1) q (S.d q (q-1) x) + _ + x = _
  unfold closedAt at hx
  rw [hx,map_zero,zero_add]
  rfl

theorem reflectBoundary (e : HomotopyEquiv S T) (x : S.X q) (hx : closedAt S q x)
    (z : T.X (q+1)) (hz : T.d (q+1) q z = e.hom.f q x) :
    ∃ w, S.d (q+1) q w = x := by
  obtain ⟨w,hw⟩ := retractCycle _ e.homotopyHomInvId x hx
  refine ⟨e.inv.f (q+1) z - w,?_⟩
  have he := congrArg (fun k => k z) (e.inv.comm (q+1) q).symm
  change e.inv.f q (T.d (q+1) q z) = S.d (q+1) q (e.inv.f (q+1) z) at he
  change e.inv.f q (e.hom.f q x) = _ at hw
  rw [map_sub,← he,hz,hw,add_sub_cancel_left]

end Ordinary

theorem relative_cycle (B : Set Y) (x : Cn (regular b) q) :
    cycle (regular b) B q x ↔ closedAt
      (P202Specs.RelativeSingularChains.nonnegative ℤ ℤ ⟨Z b,full b B⟩) q (relative b B q x) := by
  cases q with
  | zero =>
    unfold closedAt
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    exact iff_of_true trivial rfl
  | succ q =>
    change supported (regular b) B (PDSpec.d _ q x) ↔
      Singular.diff (Z b) (full b B) q (relative b B (q+1) x) = 0
    rw [relative_d,relative_zero]

theorem relative_bounds (B : Set Y) (x : Cn (regular b) q) :
    bounds (regular b) B x ↔ ∃ z,
      Singular.diff (Z b) (full b B) q z = relative b B q x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨relative b B (q+1) y,?_⟩
    rw [relative_d,eq_comm,← sub_eq_zero,← map_sub,relative_zero]
    exact hy
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := relative_surj b B (q+1) z
    exact ⟨y,by rw [← relative_zero,map_sub,← relative_d,hz,sub_self]⟩
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

open SimpleMaps.Transport JointTopology.CellComparison
variable [CWStructure Y] [ConnectedSpace Y] {q n : ℕ}
abbrev projected (A : Set (Z b)) (q : ℕ) :=
  Singular.π (Z b) A q ∘ₗ upstairs b q

theorem projected_cycle {B : Set Y} {A : Set (Z b)} (he : A = full b B) (x : Cn (regular b) q) :
    cycle (regular b) B q x ↔ closedAt
      (P202Specs.RelativeSingularChains.nonnegative ℤ ℤ ⟨Z b,A⟩) q (projected A q x) := by
  subst A
  exact relative_cycle B x

theorem projected_bounds {B : Set Y} {A : Set (Z b)} (he : A = full b B) (x : Cn (regular b) q) :
    bounds (regular b) B x ↔ ∃ z, Singular.diff (Z b) A q z = projected A q x := by
  subst A
  exact relative_bounds B x

theorem projected_surj {B : Set Y} {A : Set (Z b)} (he : A = full b B) (q : ℕ) :
    Function.Surjective (projected A q) := by
  subst A
  exact relative_surj b B q

section Target
variable {V : Subcomplex Y} {ω : ∀ k, DiskOrientation.{u} k}
    {l : Choices (ContinuousMap.id Y) b V}
    [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
    (Q : Frame (ContinuousMap.id Y) b V ω l)
    {D : Chains (Pi1 Y b)} (d : Enumeration Q D)

def convertChain (q : ℕ) : Cn (regular b) q →+ D.V q :=
  (coord d q).toAddMonoidHom.comp ((Q.cmp.e.inv.f q).hom.toAddMonoidHom.comp
    (projected (b := b) Q.B.carrier q).toAddMonoidHom)

omit [ConnectedSpace Y] in
theorem coord_d (q : ℕ) x :
    D.d q (coord d (q+1) x) = coord d q ((CCell Q.B).d (q+1) q x) := by
  rw [coordBoundary]
  simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d]

theorem convertBounds (x : Cn (regular b) q) (hc : cycle (regular b) V.carrier q x) :
    bounds (regular b) V.carrier x ↔ ∃ z, D.d q z = convertChain Q d q x := by
  have he : Q.B.carrier = full b V.carrier := Q.carrier
  rw [projected_bounds he]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨coord d (q+1) (Q.cmp.e.inv.f (q+1) z),?_⟩
    rw [coord_d]
    apply (coord d q).congr_arg
    have h := congrArg (fun k => k z) (Q.cmp.e.inv.comm (q+1) q)
    change (CCell Q.B).d (q+1) q (Q.cmp.e.inv.f (q+1) z) =
      Q.cmp.e.inv.f q (Singular.diff (Z b) Q.B.carrier q z) at h
    rw [hz] at h
    exact h
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := (coord d (q+1)).surjective z
    rw [coord_d] at hz
    exact reflectBoundary Q.cmp.e.symm _ ((projected_cycle he x).mp hc) w
      ((coord d q).injective hz)

theorem represent (x : (CCell Q.B).X q) (hx : closedAt (CCell Q.B) q x) :
    ∃ c : Cn (regular b) q, cycle (regular b) V.carrier q c ∧
      ∃ w, convertChain Q d q c = D.d q w + coord d q x := by
  have he : Q.B.carrier = full b V.carrier := Q.carrier
  obtain ⟨c,hc⟩ := projected_surj he q (Q.cmp.e.hom.f q x)
  obtain ⟨w,hw⟩ := retractCycle _ Q.cmp.e.homotopyHomInvId x hx
  refine ⟨c,(projected_cycle he c).mpr ?_,coord d (q+1) w,?_⟩
  · rw [hc]
    exact closed_map _ _ hx
  · change coord d q (Q.cmp.e.inv.f q (projected Q.B.carrier q c)) = _
    rw [hc,coord_d,← map_add]
    exact congrArg (coord d q) hw

omit [ConnectedSpace Y] in
theorem downSingle (u : Lifted b q) (g : Pi1 Y b) :
    Framed.down Q q (Singular.π (Z b) Q.B.carrier q (Finsupp.single (shift g u) 1)) =
      unitG b g • Framed.down Q q (Singular.π (Z b) Q.B.carrier q (Finsupp.single u 1)) := by
  let F := (Q.action.act g).map
  let φ := TopCat.ofHom F
  let τ := (TopCat.toSSet.map φ).app (Opposite.op (SimplexCategory.mk q))
  have ht : τ u = shift g u := by
    apply (simplexEquiv (Z b) q).injective
    ext x : 1
    rw [shift_apply]
    exact Q.acts g _
  let z := Singular.π (Z b) Q.B.carrier q (Finsupp.single u 1)
  have hz : (leftS Q.action g).f q z =
      Singular.π (Z b) Q.B.carrier q (Finsupp.single (shift g u) 1) := by
    have eq := congrArg (fun k => k.f q (Finsupp.single u (1 : ℤ)))
      (P202Specs.RelativeSingularChains.projection_map
        (P202Specs.SingularChains.chainFunctor ℤ ℤ)
        (JointTopology.CellChains.onTotal Q.B Q.B (Q.action.act g) (Q.action.stable g)))
    change (leftS Q.action g).f q z = Singular.π (Z b) Q.B.carrier q
      (Finsupp.mapDomain τ (Finsupp.single u 1)) at eq
    rw [Finsupp.mapDomain_single,ht] at eq
    exact eq
  rw [← hz]
  have hh := congrArg (fun k => k z) (Q.cmp.backward g q)
  change Q.cmp.e.inv.f q ((leftS Q.action g).f q z) =
    leftC Q.action g q (Q.cmp.e.inv.f q z) at hh
  exact (congrArg (Q.coord q) hh).trans (Q.equivariant q g _)

/-- The cellular coordinate formula agrees with the singular cap in the
regular system, after projection and inverse cellular comparison. -/
theorem convertCap {a : Co (regular b) p} {W : Set Y} {x : E b W n q}
    (h : Corresponds (x.val p) a) (e : p+q=n)
    (c : P202Specs.SingularChains.Chains ℤ Y n) (s : Simplex Y n → Lifted b n)
    (hs : ∀ r y, (simplexEquiv (Z b) n (s r) y).val.1 = simplexEquiv Y n r y) :
    convertChain Q d q (cap (regular b) e a c) = capMap Q d W c s s q x := by
  rw [capMap_eq Q d W c s s e]
  funext j
  let L := (Finsupp.lapply (d.index q j) : FreeDeck b V q →ₗ[ℤ] groupRing b) ∘ₗ
    Framed.down Q q ∘ₗ Singular.π (Z b) Q.B.carrier q
  exact eval_cap h e c s hs L (fun u g =>
    congrArg (fun z : FreeDeck b V q => z (d.index q j)) (downSingle Q u g))

variable {W : Set Y} {c : P202Specs.SingularChains.Chains ℤ Y n}
    (s : Simplex Y n → Lifted b n)
    (hs : ∀ r y, (simplexEquiv (Z b) n (s r) y).val.1 = simplexEquiv Y n r y)
    (pd : capDuality (regular b) W V.carrier c)

include hs pd in
theorem targetBounds (e : p+q=n) {k : ℤ} (hk : k = q)
    {x : E b W n k} {a : Co (regular b) p}
    (ha : cocycle (regular b) W a) (h : Corresponds (x.val p) a)
    (hy : ∃ y, D.d k y = capMap Q d W c s s k x) :
    cobounds (regular b) W p a := by
  subst k
  have hx := (pd.1 p q e).1 a ha
  apply hx.2.mp
  apply (convertBounds Q d _ hx.1).mpr
  rw [convertCap Q d h e c s hs]
  exact hy

include hs pd in
theorem targetInj (i : ℤ) (x : E b W n (i+1)) (hx : diff b W n i x = 0)
    (hy : ∃ y, D.d (i+1) y = capMap Q d W c s s (i+1) x) :
    ∃ v, diff b W n (i+1) v = x := by
  by_cases h : i+1 < 0 ∨ (n : ℤ) < i+1
  · exact ⟨0,by rw [map_zero,outside x h]⟩
  let j := (i+1).toNat
  let k := n-j
  have hj : i+1 = (j : ℤ) := by omega
  have he : (k : ℤ)+(i+1)=n := by omega
  obtain ⟨a,ha,hh⟩ := fromCycle he hx
  exact fromCoboundary he (by omega) hh
    (targetBounds Q d s hs pd (q := j) (by omega) hj ha hh hy)

include hs pd in
theorem targetSurNat (q : ℕ) (y : (CCell Q.B).X q) (hy : closedAt (CCell Q.B) q y) :
    ∃ (x : E b W n q) (w : D.V (q+1)), (∀ k, alt b k (x.val k) = 0) ∧
      capMap Q d W c s s q x + D.d q w = coord d q y := by
  obtain ⟨z,hz,w,hw⟩ := represent Q d y hy
  by_cases hq : q ≤ n
  · let k := n-q
    have he : k+q=n := by omega
    obtain ⟨a,ha,hc⟩ := (pd.1 k q he).2 z hz
    obtain ⟨v,hv⟩ := encode a
    have hc' := hv.delta.zero_iff.mpr ha.2
    obtain ⟨x,hx⟩ := realize (n := n) (i := q) (by omega : (k : ℤ)+q=n)
      (by omega) (hv.admissible_of ha.1) (fun _ => hc')
    have hsub : cycle (regular b) V.carrier q (z - cap (regular b) he a c) := by
      have e : Q.B.carrier = full b V.carrier := Q.carrier
      have hz' := (projected_cycle e z).mp hz
      have ha' := (projected_cycle e _).mp ((pd.1 k q he).1 a ha).1
      apply (projected_cycle e _).mpr
      unfold closedAt at *
      rw [map_sub,map_sub,hz',ha',sub_zero]
    obtain ⟨t,ht⟩ := (convertBounds Q d _ hsub).mp hc
    have hx' : Corresponds (x.val k) a := hx.symm ▸ hv
    rw [map_sub,hw,convertCap Q d hx' he c s hs] at ht
    refine ⟨x,t-w,?_,?_⟩
    · intro j
      by_cases hj : j = k
      · subst j; rw [hx]; exact hc'
      rw [(x.property j).2.1 (by omega),map_zero]
    · rw [map_sub,ht]
      abel
  · obtain ⟨t,ht⟩ := (convertBounds Q d z hz).mp ((pd.2 q (by omega)).2 z hz)
    refine ⟨0,t-w,fun _ => map_zero _,?_⟩
    rw [map_zero,zero_add,map_sub,ht,hw,add_sub_cancel_left]

omit [CWStructure Y] [ConnectedSpace Y] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)] in
theorem diff_zero_all {i : ℤ} {x : E b W n (i+1)}
    (h : ∀ k, alt b k (x.val k) = 0) : diff b W n i x = 0 := by
  apply Subtype.ext
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    change (-1 : ℤ)^(k+1) • alt b k (x.val k) = 0
    rw [h,smul_zero]

include hs pd in
theorem targetSur (i : ℤ) (y : D.V (i+1)) (hy : D.d i y = 0) :
    ∃ v w, diff b W n i v = 0 ∧ capMap Q d W c s s (i+1) v + D.d (i+1) w = y := by
  by_cases hi : i+1 < 0
  · refine ⟨0,0,map_zero _,?_⟩
    funext j
    have := j.isLt
    have := d.negative (i+1) hi
    omega
  by_cases he : i = -1
  · subst i
    obtain ⟨x,rfl⟩ := (coord d 0).surjective y
    obtain ⟨v,w,hv,hw⟩ := targetSurNat Q d s hs pd 0 x (by
      unfold closedAt
      rw [HomologicalComplex.shape _ _ _ (by simp)]
      rfl)
    exact ⟨v,w,diff_zero_all hv,hw⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat,by omega⟩
  obtain ⟨x,rfl⟩ := (coord d (j+1)).surjective y
  rw [coord_d] at hy
  obtain ⟨v,w,hv,hw⟩ := targetSurNat Q d s hs pd (j+1) x
    ((coord d j).injective (hy.trans (map_zero _).symm))
  exact ⟨v,w,diff_zero_all hv,hw⟩

end Target
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

variable {X : TopCat.{u}} {f : C(X,Y)} {n q : ℕ} {W : Set Y}
abbrev TSpace (f : C(X,Y)) (b : Y) := CapSectionSpec.Total f b
abbrev Sx (f : C(X,Y)) (b : Y) (q : ℕ) := Simplex (TSpace f b) q
abbrev SC (X : TopCat.{u}) (k : ℕ) := P202Specs.SingularChains.Chains ℤ X k

structure Lifts (f : C(X,Y)) (b : Y) (n : ℕ) where
  s : Simplex X n → Sx f b n
  t : Simplex X n → Lifted b n
  hs : ∀ r y, (simplexEquiv (TSpace f b) n (s r) y).val.1 = simplexEquiv X n r y
  ht : ∀ r y, (simplexEquiv (Z b) n (t r) y).val.2 =
    (simplexEquiv (TSpace f b) n (s r) y).val.2

def lifts [CWStructure Y] [ConnectedSpace Y] (f : C(X,Y)) (b : Y) (n : ℕ) :
    Lifts f b n := by
  have hp := Covering.pullCovering f (cover b)
  choose s t h k using compatibleLifts f b (covering_to_library hp) hp.1 n
  exact ⟨s,t,h,k⟩

def Related (u v : Sx f b p) (g : Pi1 Y b) :=
  ∀ r, simplexEquiv (TSpace f b) p v r = move g (simplexEquiv (TSpace f b) p u r)

theorem Related.restrict {u v : Sx f b p} {g : Pi1 Y b} (h : Related u v g)
    (i : ⦋q⦌ ⟶ ⦋p⦌) : Related (restrictFace u i) (restrictFace v i) g :=
  fun r => h ((SimplexCategory.toTop₀.map i).hom r)

theorem lifts_related [CWStructure Y] [ConnectedSpace Y] (l : Lifts f b n) (r : Simplex X n)
    (u : Sx f b n) (v : Lifted b n)
    (hu : ∀ y, (simplexEquiv (TSpace f b) n u y).val.1 = simplexEquiv X n r y)
    (hv : ∀ y, (simplexEquiv (Z b) n v y).val.2 = (simplexEquiv (TSpace f b) n u y).val.2) :
    ∃ g : Pi1 Y b, Related (l.s r) u g ∧ Related (l.t r) v g := by
  let a (z : Sx f b n) := fun y => (simplexEquiv (TSpace f b) n z y).val.2
  have ca (z) : Continuous (a z) :=
    continuous_snd.comp (continuous_subtype_val.comp (simplexEquiv (TSpace f b) n z).continuous)
  have he (y) : endpoint ⊥ (a (l.s r) y) = endpoint ⊥ (a u y) :=
    (simplexEquiv (TSpace f b) n (l.s r) y).property.symm.trans
      ((congrArg f ((l.hs r y).trans (hu y).symm)).trans (simplexEquiv (TSpace f b) n u y).property)
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive _ _ (he (.single 0))
  have eq := (covering_to_library (cover b)).eq_of_comp_eq
    ((HCover.continuous_prepend g).comp (ca (l.s r))) (ca u)
    (funext he) (.single 0) hg
  refine ⟨g,fun y => Subtype.ext (Prod.ext ((hu y).trans (l.hs r y).symm)
    (congrFun eq y).symm),?_⟩
  intro y
  have e : (simplexEquiv (Z b) n v y).val.2 =
      prepend g (simplexEquiv (Z b) n (l.t r) y).val.2 := by
    rw [hv,l.ht]; exact (congrFun eq y).symm
  apply Subtype.ext
  apply Prod.ext _ e
  exact (simplexEquiv (Z b) n v y).property.trans
    ((congrArg (endpoint ⊥) e).trans (simplexEquiv (Z b) n (l.t r) y).property.symm)

variable {M : Type u} [AddCommGroup M] [Module (groupRing b) M]
def pairVal (e : p+q=n) (a : Values b p) (L : Sx f b q → M)
    (u : Sx f b n) (v : Lifted b n) :=
  a (interval v 0 p (by omega)) • L (interval u p q e.le)

def equivariantTest (L : Sx f b q → M) :=
  ∀ u v g, Related u v g → L v = unitG b g • L u

theorem pair_independent (e : p+q=n) {a : Values b p} (ha : a ∈ admissible b W p)
    {L : Sx f b q → M} (hL : equivariantTest L)
    {u u' : Sx f b n} {v v' : Lifted b n} {g : Pi1 Y b}
    (hu : Related u u' g) (hv : Related v v' g) :
    pairVal e a L u' v' = pairVal e a L u v := by
  unfold pairVal
  erw [ha.2 _ _ g (hv.restrict (intervalInclusion 0 p n (by omega))),
    hL _ _ g (hu.restrict (intervalInclusion p q n e.le)),← mul_smul]
  simp [unitG,mul_assoc,MonoidAlgebra.single_mul_single]
  rw [show MonoidAlgebra.single (1 : Pi1 Y b) (1 : ℤ) = 1 from rfl,mul_one]; rfl

def testDiff (L : Sx f b q → M) (u : Sx f b (q+1)) :=
  ∑ j : Fin (q+2), (-1 : ℤ)^j.val • L (face j u)

/-- Evaluate the two factors in Alexander–Whitney's boundary identity
on the lifted target front face and lifted source back face. -/
theorem pairBoundary (a : Values b p) (L : Sx f b q → M)
    (u : Sx f b (p+q+1)) (v : Lifted b (p+q+1)) :
    pairVal (p := p+1) (q := q) (by omega) (alt b p a) L u v +
      (-1 : ℤ)^p • pairVal (p := p) (q := q+1) (by omega) a (testDiff L) u v =
    ∑ i : Fin (p+q+2), (-1 : ℤ)^i.val • pairVal rfl a L (face i u) (face i v) := by
  let φ : SC (Z b) p →ₗ[ℤ] SC (TSpace f b) q →ₗ[ℤ] M :=
    Finsupp.llift _ ℤ ℤ _ (fun x => Finsupp.llift _ ℤ ℤ _ (fun y => a x • L y))
  have ht (x : Lifted b p) (y : Sx f b q) :
      TensorProduct.lift φ ((Finsupp.single x 1) ⊗ₜ[ℤ] (Finsupp.single y 1)) =
        a x • L y := by
    simp [φ,Finsupp.llift_apply]
  have h := P202.AlexanderWhitney.component_identity ℤ (Z b) (TSpace f b) p q v u
  rw [P202.AlexanderWhitney.leftBoundary_basis,P202.AlexanderWhitney.rightBoundary_basis] at h
  have hh := congrArg (TensorProduct.lift φ) h
  simp only [map_add,map_sum,map_zsmul,ht] at hh
  simp only [pairVal,alt,LinearMap.coe_mk,AddHom.coe_mk,testDiff,Finset.sum_smul,
    Finset.smul_sum,smul_assoc,smul_comm (M := groupRing b) (N := ℤ)]
  simpa only [Finset.smul_sum] using hh

def evalPair (l : Lifts f b n) (e : p+q=n) (a : Values b p) (L : Sx f b q → M) :
    SC X n →ₗ[ℤ] M :=
  Finsupp.llift _ ℤ ℤ _ (fun r => pairVal e a L (l.s r) (l.t r))

theorem evalSingle (l : Lifts f b n) (e : p+q=n) (a : Values b p)
    (L : Sx f b q → M) (r : Simplex X n) :
    evalPair l e a L (Finsupp.single r 1) = pairVal e a L (l.s r) (l.t r) := by
  simp [evalPair,Finsupp.llift_apply]

theorem pairZero {A U : Set X} (l : Lifts f b n) (e : p+q=n)
    {a : Values b p} (ha : a ∈ admissible b W p) {L : Sx f b q → M}
    (hL : ∀ u, (∀ y, (simplexEquiv (TSpace f b) q u y).val.1 ∈ U) → L u = 0)
    (h : Set.MapsTo f A W ∨ A ⊆ U)
    (c : SC X n) (hc : Singular.π X A n c = 0) : evalPair l e a L c = 0 := by
  rw [evalPair,Finsupp.llift_apply,Finsupp.lift_apply]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro r hr
  have hi : inside A r := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hr ((proj_zero c).mp hc r hn)
  unfold pairVal
  dsimp only
  rcases h with h|h
  · have hv (y) : (simplexEquiv (Z b) n (l.t r) y).val.1 ∈ W := by
      have eq := (simplexEquiv (Z b) n (l.t r) y).property
      rw [l.ht,← (simplexEquiv (TSpace f b) n (l.s r) y).property,l.hs] at eq
      change (simplexEquiv (Z b) n (l.t r) y).val.1 = f (simplexEquiv X n r y) at eq
      rw [eq]; exact h (hi y)
    rw [ha.1 (interval (l.t r) 0 p (by omega)) (fun y => hv ((SimplexCategory.toTop₀.map (intervalInclusion 0 p n (by omega))).hom y)),
      zero_smul,smul_zero]
  · have hu (y) : (simplexEquiv (TSpace f b) n (l.s r) y).val.1 ∈ U :=
      (l.hs r y).symm ▸ h (hi y)
    rw [hL (interval (l.s r) p q e.le) (fun y => hu ((SimplexCategory.toTop₀.map (intervalInclusion p q n e.le)).hom y)),
      smul_zero,smul_zero]

theorem evalBoundary [CWStructure Y] [ConnectedSpace Y]
    (l : Lifts f b (p+q+1)) (k : Lifts f b (p+q))
    {a : Values b p} (ha : a ∈ admissible b W p)
    {L : Sx f b q → M} (hL : equivariantTest L) (c : SC X (p+q+1)) :
    evalPair l (p := p+1) (q := q) (by omega) (alt b p a) L c +
      (-1 : ℤ)^p • evalPair l (p := p) (q := q+1) (by omega) a (testDiff L) c =
    evalPair k rfl a L (boundary ℤ ℤ X (p+q) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,smul_add,map_add,map_add,← hx,← hy]; abel
  | single r m =>
    rw [show Finsupp.single r m = m • Finsupp.single r (1 : ℤ) by simp]
    simp only [map_zsmul,evalSingle,P202.SingularChains.boundary_single,map_sum]
    rw [smul_comm ((-1 : ℤ)^p) m,← smul_add,pairBoundary]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨g,hu,hv⟩ := lifts_related k (face i r) (face i (l.s r)) (face i (l.t r))
      (fun y => l.hs r (faceInclusion i y)) (fun y => l.ht r (faceInclusion i y))
    rw [pair_independent rfl ha hL hu hv]
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport
variable {X : TopCat.{u}} {f : C(X,Y)} {n q : ℕ} {W : Set Y}
variable {M N : Type u} [AddCommGroup M] [Module (groupRing b) M]
    [AddCommGroup N] [Module (groupRing b) N]
    (l : Lifts f b n) (c : SC X n)

def weighPart (W : Set Y) (e : p+q=n) (L : Sx f b q → M) :
    E b W n q →ₗ[groupRing b] M where
  toFun x := evalPair l e (x.val p) L c
  map_add' x y := by
    simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,pairVal,Submodule.coe_add,
      Pi.add_apply,add_smul,smul_add,Finsupp.sum,Finset.sum_add_distrib]
  map_smul' g x := by
    simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,pairVal,SetLike.val_smul,
      Pi.smul_apply,RingHom.id_apply,Finsupp.sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_eq_mul,mul_smul,smul_comm (c r)]

def weigh (W : Set Y) (L : Sx f b q → M) : E b W n q →ₗ[groupRing b] M :=
  if h : q ≤ n then weighPart l c W (p := n-q) (by omega) L else 0

theorem weigh_eq (e : p+q=n) (L : Sx f b q → M) (x : E b W n q) :
    weigh l c W L x = evalPair l e (x.val p) L c := by
  have eq : n-q=p := by omega
  rw [weigh,dite_eq_left (by omega)]
  exact congrArg (fun F : E b W n q →ₗ[groupRing b] M => F x)
    (show weighPart l c W (p := n-q) (by omega) L = weighPart l c W e L by congr 1)

theorem weigh_map (L : Sx f b q → M) (x : E b W n q) (T : M →ₗ[groupRing b] N) :
    T (weigh l c W L x) = weigh l c W (fun u => T (L u)) x := by
  by_cases he : q ≤ n
  · rw [weigh_eq l c (p := n-q) (by omega),weigh_eq l c (p := n-q) (by omega)]
    simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,pairVal,Finsupp.sum,
      map_sum,map_zsmul,map_smul]
  simp [weigh,he]

theorem weigh_add (L L' : Sx f b q → M) (x : E b W n q) :
    weigh l c W (fun u => L u + L' u) x = weigh l c W L x + weigh l c W L' x := by
  by_cases he : q ≤ n
  · simp only [weigh_eq l c (p := n-q) (q := q) (by omega),evalPair,Finsupp.llift_apply,
      Finsupp.lift_apply,pairVal,Finsupp.sum,smul_add,Finset.sum_add_distrib]
  simp [weigh,he]

theorem weigh_diff [CWStructure Y] [ConnectedSpace Y] {A U : Set X}
    (hc : c ∈ cycles A n) (h : Set.MapsTo f A W ∨ A ⊆ U)
    (L : Sx f b q → M) (hL : equivariantTest L)
    (hz : ∀ u, (∀ y, (simplexEquiv (TSpace f b) q u y).val.1 ∈ U) → L u = 0)
    (x : E b W n (q+1 : ℕ)) :
    weigh l c W (testDiff L) x = weigh l c W L (diff b W n q x) := by
  by_cases hq : n < q+1
  · have he := outside x (by omega)
    rw [he,map_zero,map_zero,map_zero]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+q+1 := ⟨n-(q+1),by omega⟩
  let l' := lifts f b (k+q)
  have he := evalBoundary l l' (x.property k).1 hL c
  have hπ : Singular.π X A (k+q) (boundary ℤ ℤ X (k+q) c) = 0 := hc
  rw [pairZero l' rfl (x.property k).1 hz h _ hπ] at he
  rw [weigh_eq l c (p := k) (by omega),weigh_eq l c (p := k+1) (by omega)]
  change _ = evalPair l _ ((-1 : ℤ)^(k+1) • alt b k (x.val k)) L c
  have sm (z : ℤ) (v : Values b (k+1)) :
      evalPair l (p := k+1) (by omega) (z • v) L c =
        z • evalPair l (p := k+1) (by omega) v L c := by
    simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,pairVal,Finsupp.sum,
      Pi.smul_apply,smul_assoc,Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
  rw [sm,eq_neg_of_add_eq_zero_left he,pow_succ,mul_neg_one,neg_smul,smul_neg,
    neg_neg,sign_twice]
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport
variable {X X' : TopCat.{u}} {f : C(X,Y)} {g : C(X',Y)} {q n : ℕ} {W : Set Y}
    [CWStructure X] [CWStructure X'] {U : Subcomplex X} {V : Subcomplex X'}
    {ω : ∀ k, DiskOrientation.{u} k} {l : Choices f b U} {r : Choices g b V}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (DeckSpec.Space g b)]
    (P : Frame f b U ω l) (Q : Frame g b V ω r)
    {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)

def gen (u : Sx f b q) : (Sing P.B).X q :=
  Singular.π (TSpace f b) P.B.carrier q (Finsupp.single u 1)

theorem gen_move {u v : Sx f b q} {k : Pi1 Y b} (h : Related u v k) :
    gen P v = (leftS P.action k).f q (gen P u) := by
  let F := (P.action.act k).map
  let τ := (TopCat.toSSet.map (TopCat.ofHom F)).app (Opposite.op (SimplexCategory.mk q))
  have ht : τ u = v := by
    apply (simplexEquiv (TSpace f b) q).injective
    exact ContinuousMap.ext fun x => (P.acts k _).trans (h x).symm
  have eq := congrArg (fun j => j.f q (Finsupp.single u (1 : ℤ)))
    (P202Specs.RelativeSingularChains.projection_map
      (P202Specs.SingularChains.chainFunctor ℤ ℤ)
      (JointTopology.CellChains.onTotal P.B P.B (P.action.act k) (P.action.stable k)))
  change (leftS P.action k).f q (gen P u) = Singular.π (TSpace f b) P.B.carrier q
    (Finsupp.mapDomain τ (Finsupp.single u 1)) at eq
  rw [Finsupp.mapDomain_single,ht] at eq
  exact eq.symm

theorem gen_zero (u : Sx f b q) (hu : ∀ y, (simplexEquiv (TSpace f b) q u y).val.1 ∈ U.carrier) :
    gen P u = 0 := by
  apply (proj_zero (A := P.B.carrier) (T := TSpace f b) (Finsupp.single u 1)).mpr
  intro v hv
  apply Finsupp.single_eq_of_ne
  rintro rfl
  apply hv
  rw [P.carrier]
  exact hu

theorem gen_diff (u : Sx f b (q+1)) :
    (Sing P.B).d (q+1) q (gen P u) =
      ∑ j : Fin (q+2), (-1 : ℤ)^j.val • gen P (face j u) := by
  have e := congrArg (fun h => h (Finsupp.single u (1 : ℤ)))
    ((P202Specs.RelativeSingularChains.projection (P202Specs.SingularChains.chainFunctor ℤ ℤ)
      ⟨TSpace f b,P.B.carrier⟩).comm (q+1) q)
  change (Sing P.B).d (q+1) q (gen P u) = Singular.π (TSpace f b) P.B.carrier q
    (boundary ℤ ℤ (TSpace f b) q (Finsupp.single u 1)) at e
  rw [e,P202.SingularChains.boundary_single,map_sum]
  simp only [map_zsmul,gen]

def test (H : (Sing P.B).X q ⟶ (CCell Q.B).X p) (u : Sx f b q) : D.V p :=
  coord d p (H (gen P u))

theorem test_equiv (H : (Sing P.B).X q ⟶ (CCell Q.B).X p)
    (hh : ∀ k, (leftS P.action k).f q ≫ H = H ≫ leftC Q.action k p) :
    equivariantTest (test P Q d H) := by
  intro u v k h
  unfold test
  rw [gen_move P h]
  have eq : H ((leftS P.action k).f q (gen P u)) = leftC Q.action k p (H (gen P u)) :=
    congrArg (fun t => t (gen P u)) (hh k)
  rw [eq]
  change GeometryRows.readRows _ (Q.coord p _) = _
  rw [Q.equivariant,map_smul]
  rfl

theorem test_zero (H : (Sing P.B).X q ⟶ (CCell Q.B).X p)
    (u : Sx f b q) (hu : ∀ y, (simplexEquiv (TSpace f b) q u y).val.1 ∈ U.carrier) :
    test P Q d H u = 0 := by
  rw [test,gen_zero P u hu,map_zero,map_zero]

theorem test_diff (H : (Sing P.B).X q ⟶ (CCell Q.B).X p) (u : Sx f b (q+1)) :
    testDiff (test P Q d H) u = coord d p (H ((Sing P.B).d (q+1) q (gen P u))) := by
  rw [gen_diff,map_sum,map_sum]
  simp only [testDiff,test,map_zsmul]

theorem weigh_cap (k : Lifts f b n) (c : SC X n) (x : E b W n q) :
    weigh k c W (test P P a (P.cmp.e.inv.f q)) x =
      capMap P a W c k.s k.t q x := by
  by_cases hq : q ≤ n
  · have h : n-q+q=n := by omega
    rw [weigh_eq k c h,capMap_eq P a W c k.s k.t h]
    funext j
    simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,pairVal,
      Finsupp.sum,Finset.sum_apply,Pi.smul_apply,capPart,LinearMap.coe_mk,AddHom.coe_mk]
    rfl
  rw [capMap_high P a W c k.s k.t _ (by omega),weigh,dite_eq_right hq]

theorem coord_boundary (q : ℕ) x :
    C.d q (coord a (q+1) x) = coord a q ((CCell P.B).d (q+1) q x) := by
  rw [coordBoundary]
  simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d]

include a in
theorem negative_zero {i : ℤ} (hi : i < 0) (x y : C.V i) : x = y := by
  funext j
  have := j.isLt
  have := a.negative i hi
  omega

theorem capComm [CWStructure Y] [ConnectedSpace Y]
    (k : Lifts f b n) {A : Set X} (c : SC X n) (hc : c ∈ cycles A n)
    (h : Set.MapsTo f A W ∨ A ⊆ U.carrier)
    (i : ℤ) (x : E b W n (i+1)) :
    C.d i (capMap P a W c k.s k.t (i+1) x) =
      capMap P a W c k.s k.t i (diff b W n i x) := by
  cases i with
  | negSucc i => exact negative_zero P a (by omega) _ _
  | ofNat i =>
    let L := fun q => test P P a (P.cmp.e.inv.f q)
    have he : (fun u => C.d i (L (i+1) u)) = testDiff (L i) := by
      funext u
      rw [test_diff]
      unfold L test
      rw [coord_boundary]
      exact congrArg (coord a i) (congrArg (fun t => t (gen P u)) (P.cmp.e.inv.comm (i+1) i))
    change C.d i (capMap P a W c k.s k.t (i+1 : ℕ) x) = capMap P a W c k.s k.t i _
    rw [← weigh_cap P a k c (q := i+1),← weigh_cap P a k c (q := i)]
    refine (weigh_map k c (L (i+1)) (W := W) x (C.d i)).trans ?_
    change weigh k c W (fun u => C.d i (L (i+1) u)) x = _
    rw [he]
    exact weigh_diff k c hc h _ (test_equiv P P a _ (fun g => P.cmp.backward g i))
      (test_zero P P a _) x
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

variable {X : TopCat.{u}} {n q : ℕ} {W : Set Y} [CWStructure X] [CWStructure Y]
    [ConnectedSpace Y] {f : X ⟶ Y} {U : Subcomplex X} {V : Subcomplex Y}
    {ω : ∀ k, DiskOrientation.{u} k} {l : Choices f.hom b U} {r : Choices (ContinuousMap.id Y) b V}
    [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
    (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
    {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
    (F : C(DeckSpec.Space f.hom b, DeckSpec.Space (ContinuousMap.id Y) b))
    (hF : Set.MapsTo F P.B.carrier Q.B.carrier)
    (hf : ∀ z, (F z).val = (f z.val.1,z.val.2))
    (k : Lifts f.hom b n) (j : Lifts (ContinuousMap.id Y) b n)

abbrev post {X Y : TopCat.{u}} (φ : X ⟶ Y) (s : Simplex X n) : Simplex Y n :=
  (TopCat.toSSet.map φ).app (Opposite.op (SimplexCategory.mk n)) s

abbrev pushTest (q : ℕ) :=
  test P Q d ((continuousPush P.B Q.B F hF).f q ≫ Q.cmp.e.inv.f q)

include hf in
omit [ConnectedSpace Y] in
theorem pushedGen (e : p+q=n) (s : Simplex X n) :
    (continuousPush P.B Q.B F hF).f q (gen P (interval (k.s s) p q (by omega))) =
    gen Q (interval (k.t s) p q (by omega)) := by
  let u := interval (k.s s) p q e.le
  let G : TSpace f.hom b ⟶ Z b := TopCat.ofHom F
  have eq : post G u = interval (k.t s) p q e.le := by
    apply (simplexEquiv (Z b) q).injective
    apply ContinuousMap.ext
    intro y
    let t := (SimplexCategory.toTop₀.map (intervalInclusion p q n e.le)).hom y
    change F (simplexEquiv (TSpace f.hom b) n (k.s s) t) = simplexEquiv (Z b) n (k.t s) t
    apply Subtype.ext
    rw [hf]
    apply Prod.ext _ (k.ht s t).symm
    exact (simplexEquiv (TSpace f.hom b) n (k.s s) t).property.trans
      ((congrArg (endpoint ⊥) (k.ht s t).symm).trans (simplexEquiv (Z b) n (k.t s) t).property.symm)
  have hh := congrArg (fun z => z.f q (Finsupp.single u (1 : ℤ)))
    (P202Specs.RelativeSingularChains.projection_map
      (P202Specs.SingularChains.chainFunctor ℤ ℤ) (continuousPair P.B Q.B F hF))
  change (continuousPush P.B Q.B F hF).f q (gen P u) = Singular.π (Z b) Q.B.carrier q
    (Finsupp.mapDomain (post (n := q) G) (Finsupp.single u 1)) at hh
  rw [Finsupp.mapDomain_single,eq] at hh
  exact hh

include hf in
theorem pushCap {x : E b W n q} (c : SC X n) :
    capMap Q d W (((chainMap ℤ ℤ f).f n).hom c) j.s j.t q x =
      weigh k c W (pushTest P Q d F hF q) x := by
  rw [← weigh_cap Q d j]
  by_cases hq : q ≤ n
  · let m := n-q
    have e : m+q=n := by omega
    rw [weigh_eq j _ e,weigh_eq k _ e]
    let L := test Q Q d (Q.cmp.e.inv.f q)
    have hL : equivariantTest L := test_equiv Q Q d _ (fun g => Q.cmp.backward g q)
    have aux (s : Simplex X n) :
        pairVal e (x.val m) L (j.s (post f s)) (j.t (post f s)) =
          pairVal e (x.val m) (pushTest P Q d F hF q) (k.s s) (k.t s) := by
      have hu (y) : (simplexEquiv (Z b) n (k.t s) y).val.1 =
          simplexEquiv Y n (post f s) y := by
        have hh := (simplexEquiv (Z b) n (k.t s) y).property
        rw [k.ht,← (simplexEquiv (TSpace f.hom b) n (k.s s) y).property,k.hs] at hh
        exact hh
      obtain ⟨g,hs,ht⟩ := lifts_related j (post f s) (k.t s) (k.t s) hu (fun _ => rfl)
      rw [← pair_independent e (x.property m).1 hL hs ht]
      have eq : pushTest P Q d F hF q (interval (k.s s) m q e.le) =
          L (interval (k.t s) m q e.le) :=
        congrArg (fun z => coord d q (Q.cmp.e.inv.f q z)) (pushedGen P Q F hF hf k e s)
      unfold pairVal
      rw [eq]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | single s z =>
      rw [P202.SingularChains.chainMap_single]
      simp only [evalPair,Finsupp.llift_apply,Finsupp.lift_apply,
        Finsupp.sum_single_index,zero_smul]
      exact congrArg (fun a => z • a) (aux s)
  simp [weigh,hq]

variable (p₀ : Map C D) (R : CCell P.B ⟶ CCell Q.B)
    (hr : ∀ (q : ℕ) x, p₀.app q (coord a q x) = coord d q (R.f q x))
    (H : Homotopy (continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv) (P.cmp.e.inv ≫ R))
    (hH : ∀ g i j, (leftS P.action g).f i ≫ H.hom i j = H.hom i j ≫ leftC Q.action g j)
    {A : Set X} (c : SC X n) (hc : c ∈ cycles A n) (h : Set.MapsTo f.hom A W ∨ A ⊆ U.carrier)

abbrev backTest (q : ℕ) := test P Q d (H.hom q (q+1))
abbrev mainTest (q : ℕ) := test P P a (P.cmp.e.inv.f q)

/-- Weight the equivariant comparison homotopy by the same front-face
coefficients used for the source cap. -/
def hom (W : Set Y) (i : ℤ) : E b W n i →ₗ[groupRing b] D.V (i+1) :=
  match i with
  | .ofNat q => weigh k c W (backTest P Q d F hF R H q)
  | .negSucc _ => 0

open HomologicalComplex
include hr in
omit [ConnectedSpace Y] in
theorem equation (u : Sx f.hom b (q+1)) :
    pushTest P Q d F hF (q+1) u =
      p₀.app (q+1 : ℕ) (mainTest P a (q+1) u) +
      D.d (q+1 : ℕ) (backTest P Q d F hF R H (q+1) u) +
      testDiff (backTest P Q d F hF R H q) u := by
  have he := H.comm (q+1)
  rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (q+1+1) (q+1) from rfl)] at he
  unfold mainTest backTest
  rw [test_diff]
  unfold pushTest test
  rw [hr,coord_boundary,← map_add,← map_add]
  apply congrArg
  have ht := congrArg (fun j => j (gen P u)) he
  rw [comp_f,comp_f] at ht
  refine ht.trans ?_
  change H.hom q (q+1) ((Sing P.B).d (q+1) q (gen P u)) +
    (CCell Q.B).d (q+1+1) (q+1) (H.hom (q+1) (q+1+1) (gen P u)) +
    R.f (q+1) (P.cmp.e.inv.f (q+1) (gen P u)) = _
  rw [add_comm (H.hom _ _ _ + _), add_comm (H.hom _ _ _),← add_assoc]

include hr in
omit [ConnectedSpace Y] in
theorem equationZero (u : Sx f.hom b 0) :
    pushTest P Q d F hF 0 u =
      p₀.app 0 (mainTest P a 0 u) + D.d 0 (backTest P Q d F hF R H 0 u) := by
  have he := H.comm 0
  rw [dNext_eq_zero _ _ (by simp),zero_add,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),comp_f,comp_f] at he
  unfold mainTest backTest pushTest test
  change _ = p₀.app (0 : ℕ) _ + D.d (0 : ℕ) _
  rw [hr,coord_boundary,← map_add]
  apply congrArg
  refine (congrArg (fun j => j (gen P u)) he).trans ?_
  exact add_comm _ _


include hr hf hH hc h in
theorem capNatural (i : ℤ) (x : E b W n (i+1)) :
    capMap Q d W (((chainMap ℤ ℤ f).f n).hom c) j.s j.t (i+1) x =
      p₀.app (i+1) (capMap P a W c k.s k.t (i+1) x) +
      D.d (i+1) (hom P Q d F hF k R H c W (i+1) x) +
      hom P Q d F hF k R H c W i (diff b W n i x) := by
  by_cases hi : i+1 < 0
  · exact negative_zero Q d hi _ _
  by_cases he : i = -1
  · subst i
    refine (pushCap P Q d F hF hf k j (q := 0) (x := x) c).trans ?_
    have eq := funext (equationZero P Q a d F hF p₀ R hr H)
    rw [eq,weigh_add]
    erw [← weigh_map k c (mainTest P a 0) x (p₀.app 0),
      ← weigh_map k c (backTest P Q d F hF R H 0) x (D.d 0)]
    have e := weigh_cap P a k c (q := 0) (W := W) x
    unfold mainTest
    rw [e]
    change _ = _ + (0 : D.V 0)
    rw [add_zero]
    rfl
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, i = (t : ℤ) := ⟨i.toNat,by omega⟩
  refine (pushCap P Q d F hF hf k j (q := t+1) (x := x) c).trans ?_
  have eq := funext (equation P Q a d F hF p₀ R hr H (q := t))
  rw [eq,weigh_add,weigh_add]
  have htest := weigh_diff k c hc h (backTest P Q d F hF R H t)
    (test_equiv P Q d _ (fun g => hH g t (t+1))) (test_zero P Q d _) x
  rw [htest]
  have h₁ := weigh_map k c (mainTest P a (t+1)) (W := W) x (p₀.app (t+1 : ℕ))
  have h₂ := weigh_map k c (backTest P Q d F hF R H (t+1)) (W := W) x (D.d (t+1 : ℕ))
  erw [← h₁,← h₂]
  unfold mainTest
  rw [weigh_cap]
  rfl
end Reversed
namespace Reversed
open SubgroupCover P202.Topology
variable {Y : TopCat.{u}} {b : Y} {p : ℕ}
open scoped Simplicial TensorProduct
open JointTopology.CellComparison SimpleMaps.Transport

set_option maxHeartbeats 1800000 in
/-- Use the pushed cycle as target representative, so the change of
fundamental cycle here uses the zero intervening chain. The remaining
homotopy comes from the cellular comparison. -/
theorem comparisonContinuous :
  ∀ {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : H A.carrier n) (w : H B.carrier n) (f : X ⟶ Y) (b : Y),
    finitePair.{u,u} A n z → finitePair.{u,u} B n w → pairDegreeOne f z w →
    ∀ (U : Subcomplex X) (V : Subcomplex Y) (W : Set Y),
    ((U.carrier = ∅ ∧ V.carrier = ∅ ∧ W = B.carrier) ∨
      (U = A ∧ V = B ∧ W = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{u} k) (l : Choices f.hom b U)
      (r : Choices (ContinuousMap.id Y) b V)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
      {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
      (p₀ : Map C D)
      (F : C(DeckSpec.Space f.hom b, DeckSpec.Space (ContinuousMap.id Y) b))
      (hF : Set.MapsTo F P.B.carrier Q.B.carrier)
      (_hf : ∀ z, (F z).val = (f z.val.1,z.val.2))
      (R : CCell P.B ⟶ CCell Q.B)
      (_hr : ∀ (q : ℕ) x, p₀.app q (coord a q x) = coord d q (R.f q x))
      (L : Homotopy (continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv) (P.cmp.e.inv ≫ R))
      (_hL : ∀ g i j, (leftS P.action g).f i ≫ L.hom i j = L.hom i j ≫ leftC Q.action g j),
      ∀ c : cycles A.carrier n, cls c = z →
      ∀ t : cycles B.carrier n, cls t = w → ((chainMap ℤ ℤ f).f n).hom c.val = t.val →
      Nonempty (Model (f := f) (n := n) a d W c.val p₀) := by
  intro X Y _ _ _ A B n z w f b _hA hB hf U V W hUV ω l r _ _ P Q C D a d p₀ F hF hf' R hr H hH
    c _hc t ht he
  have h : Set.MapsTo f.hom A.carrier W ∨ A.carrier ⊆ U.carrier := by
    rcases hUV with ⟨_,_,rfl⟩|⟨rfl,_,_⟩
    · exact Or.inl hf.1
    · exact Or.inr Set.Subset.rfl
  have h' : Set.MapsTo (ContinuousMap.id Y) B.carrier W ∨ B.carrier ⊆ V.carrier := by
    rcases hUV with ⟨_,_,rfl⟩|⟨_,rfl,_⟩
    · exact Or.inl (fun _ h => h)
    · exact Or.inr Set.Subset.rfl
  let y : SC Y n := ((chainMap ℤ ℤ f).f n).hom c.val
  have hy : y ∈ cycles B.carrier n := by unfold y; rw [he]; exact t.property
  have hd : capDuality (regular b) W V.carrier y := by
    have dual := hB.2.1 t ht (regular b)
    unfold y
    rw [he]
    rcases hUV with ⟨_,hv,hw⟩|⟨_,rfl,rfl⟩
    · rw [hv,hw]
      exact dual.1
    · exact dual.2
  let k := lifts f.hom b n
  let j₀ := lifts (ContinuousMap.id Y) b n
  let j : Lifts (ContinuousMap.id Y) b n := ⟨j₀.s,j₀.s,j₀.hs,fun _ _ => rfl⟩
  exact ⟨{
    co := E b W n
    diff := diff b W n
    front := front b W n
    source := capMap P a W c.val k.s k.t
    target := capMap Q d W y j.s j.t
    sourceFormula := capFormula P a W c.val k.s k.t k.hs k.ht
    targetFormula := capFormula Q d W y j.s j.t j.hs j.ht
    sourceComm := capComm P a k c.val c.property h
    targetComm := capComm Q d j y hy h'
    inj := targetInj Q d j.s j.hs hd
    sur := targetSur Q d j.s j.hs hd
    N := hom P Q d F hF k R H c.val W
    natural := capNatural P Q a d F hF hf' k j p₀ R hr H hH c.val c.property h }⟩

theorem comparison : ComparisonNeeded.{u} := by
  intro X Y _ _ _ A B n z w f b _hA hB hf U V W hUV ω l r _ _ P Q C D K a d m p₀ _k hm hp
    c _hc t ht he
  obtain ⟨F,hF,hf',hm'⟩ := hm.1
  have eq (g : Pi1 Y b) (x) :
      F.map ((P.action.act g).map x) = (Q.action.act g).map (F.map x) := by
    rw [P.acts,Q.acts]
    apply Subtype.ext
    rw [hf']
    change _ = ((F.map x).val.1,prepend g (F.map x).val.2)
    rw [hf']
    rfl
  obtain ⟨R,hR,H,hH⟩ := downNatural P.cmp Q.cmp F hF eq
  have hr (q : ℕ) x : p₀.app q (coord a q x) = coord d q (R.f q x) := by
    refine (GeometryRows.enumApp a d m p₀ hp q (P.coord q x)).trans ?_
    rw [hm',hR]
    rfl
  exact comparisonContinuous A B n z w f b _hA hB hf U V W hUV ω l r P Q a d p₀
    F.map hF hf' R hr H hH c _hc t ht he

end Reversed

theorem sections : Sections.{u} := sectionsOfComparison Reversed.comparison

open SimpleMaps.Transport

/-- Singular pushforward conjugated by the two cellular equivalences. -/
theorem transportPush {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {a : Action G A} {b : Action G B} (P : Comparison a) (Q : Comparison b)
    (F : C(X,Y)) (h : Set.MapsTo F A.carrier B.carrier)
    (hf : ∀ g x, F ((a.act g).map x) = (b.act g).map (F x)) :
    let S := continuousPush A B F h
    let R := P.e.hom ≫ S ≫ Q.e.inv
    (∀ g i, leftC a g i ≫ R.f i = R.f i ≫ leftC b g i) ∧
    ∃ L : Homotopy (S ≫ Q.e.inv) (P.e.inv ≫ R),
      ∀ g i j, (leftS a g).f i ≫ L.hom i j = L.hom i j ≫ leftC b g j := by
  intro S R
  have hs (g : G) (i : ℕ) : (leftS a g).f i ≫ S.f i = S.f i ≫ (leftS b g).f i := by
    suffices (leftS a g ≫ S) = (S ≫ leftS b g) by rw [← comp_f,← comp_f,this]
    unfold S continuousPush leftS JointTopology.CellComparison.push
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact hf g x))
  constructor
  · intro g i
    simp only [R,comp_f]
    rw [← Category.assoc,P.forward,Category.assoc,← Category.assoc ((leftS a g).f i),hs,
      Category.assoc,Q.backward]
    simp only [Category.assoc]
  · let L := (P.e.homotopyInvHomId.compRightId (S ≫ Q.e.inv)).symm
    refine ⟨L.trans (Homotopy.ofEq (by simp [R])),?_⟩
    intro g i j
    simp only [Homotopy.trans_hom,Homotopy.ofEq_hom,Pi.zero_apply,L,
      Homotopy.symm_hom,Homotopy.compRightId,Homotopy.compRight_hom,comp_f,
      add_zero,Preadditive.comp_neg,Preadditive.neg_comp]
    simp only [← Category.assoc,P.singular]
    simp only [Category.assoc]
    rw [← Category.assoc ((leftS a g).f j),hs,Category.assoc,Q.backward]

set_option maxHeartbeats 2500000 in
theorem continuousSections : ContinuousSections.{u} := by
  intro X Y _ _ _ A B n z w f b hA hB hf U V W hUV ω l r _ _ P Q C D a d
  let F : C(DeckSpec.Space f.hom b, DeckSpec.Space (ContinuousMap.id Y) b) :=
    ⟨fun x => ⟨(f x.val.1,x.val.2),x.property⟩, by
      apply Continuous.subtype_mk
      exact (f.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  have hF : Set.MapsTo F P.B.carrier Q.B.carrier := by
    rw [P.carrier,Q.carrier]
    have huv : Set.MapsTo f U.carrier V.carrier := by
      rcases hUV with ⟨hu,_,_⟩|⟨rfl,rfl,_⟩
      · rw [hu]; exact Set.mapsTo_empty _ _
      · exact hf.1
    exact fun _ hx => huv hx
  have eq (g : Pi1 Y b) (x) :
      F ((P.action.act g).map x) = (Q.action.act g).map (F x) := by
    rw [P.acts,Q.acts]
    rfl
  let R := P.cmp.e.hom ≫ continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv
  obtain ⟨hr,L,hL⟩ := transportPush P.cmp Q.cmp F hF eq
  choose t ht using fun q => coordLinear a d q q (R.f q) (fun g => hr g q)
  let v : ∀ i, C.V i →ₗ[groupRing b] D.V i
    | .ofNat q => t q
    | .negSucc _ => 0
  have hv : ∀ i x, D.d i (v (i+1) x) = v i (C.d i x) := by
    rintro (q|q) x
    · obtain ⟨u,rfl⟩ := (coord a (q+1)).surjective x
      change D.d q (t (q+1) _) = t q (C.d q _)
      rw [ht,Reversed.coord_boundary,Reversed.coord_boundary,ht]
      exact congrArg (coord d q) (congrArg (fun j => j u) (R.comm (q+1) q))
    · exact Reversed.negative_zero Q d (by omega) _ _
  let p : Map C D := ⟨v,hv⟩
  obtain ⟨K,⟨k⟩⟩ := Kernel.existsFiberProof p
  refine ⟨F,hF,p,K,k,fun _ => rfl,ht,?_⟩
  obtain ⟨hmap,c,y,hc,hy,he⟩ := hf
  obtain ⟨M⟩ := Reversed.comparisonContinuous A B n z w f b hA hB ⟨hmap,c,y,hc,hy,he⟩
    U V W hUV ω l r P Q a d p F hF (fun _ => rfl) R ht L hL c hc y hy he
  let := M.add
  let := M.modu
  obtain ⟨T,j,h,hl,hj,hh,hn,hi,hs,hk⟩ :=
    capSplitting M.diff M.target M.targetComm M.inj M.sur p k M.source M.sourceComm M.N M.natural
  exact ⟨c,M.front.precompose T hl,j,h,hc,
    M.front.capped (X := X) M.sourceFormula hl j hj,
    M.front.capped (X := Y) M.targetFormula hl h hh,hn,hi,hs,hk⟩

end IndexGeometry.TOP08.CapSection
