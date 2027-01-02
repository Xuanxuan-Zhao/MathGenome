import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCap

/-!
# Duality by evaluation on the collapse

The section couple is indexed by column and total cohomological degree.
Shifting the reversed Thom couple by the dimension puts its complementary
cell and homotopy degrees at the same indices. We compare the two targets
through the very map whose layers compute cap with the collapse cycle.
-/

noncomputable section
namespace IndexGeometry.TOP08.CollapseDuality
open TOP05.Couples
universe u
section Comparison
variable {C T : Couple.{u}} (M : Comparison C T) (S : Sequence C) (R : Sequence T)

/-- Isomorphism criterion expressed directly on cycles modulo boundaries. -/
structure PageIso (t : ℕ) : Prop where
  reflect : ∀ p n x, Z C t p n x → B T t p n (M.g p n x) → B C t p n x
  lift : ∀ p n y, Z T t p n y → ∃ x, Z C t p n x ∧ B T t p n (M.g p n x - y)

include S R in
/-- Lift cycles and reflect boundaries on the next page by naturality of
the differential on the current page. -/
theorem nextPage {t : ℕ} (h : PageIso M t) : PageIso M (t+1) := by
  obtain ⟨φ,rep,nat⟩ := prove_naturality C T M S R
  have inj (p n) : Function.Injective (φ t p n) := by
    intro a b e
    obtain ⟨x,hx,rfl⟩ := (S.page t p n).onto a
    obtain ⟨y,hy,rfl⟩ := (S.page t p n).onto b
    obtain ⟨_,ex⟩ := rep t p n x hx
    obtain ⟨_,ey⟩ := rep t p n y hy
    rw [ex,ey,(R.page t p n).eq] at e
    exact ((S.page t p n).eq _ _ _ _).mpr (h.reflect p n _ (Zsub hx hy) (by rw [map_sub]; exact e))
  have surj (p n) : Function.Surjective (φ t p n) := by
    intro b
    obtain ⟨y,hy,rfl⟩ := (R.page t p n).onto b
    obtain ⟨x,hx,e⟩ := h.lift p n y hy
    obtain ⟨_,ex⟩ := rep t p n x hx
    exact ⟨_,ex.trans (((R.page t p n).eq _ _ _ _).mpr e)⟩
  constructor
  · intro p n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1, by omega⟩
    intro x hz hb
    let a := p-1-t
    have ha : p = a+1+t := by unfold a; omega
    have hx := (S.nested _ _ _ _).1 hz
    obtain ⟨hy,e⟩ := rep t p _ x hx
    obtain ⟨v,hv⟩ := (R.boundaries t a p m ha _ hy).mpr hb
    obtain ⟨w,rfl⟩ := surj a m v
    apply (S.boundaries t a p m ha _ hx).mp
    exact ⟨w,inj p _ (by rw [nat,hv,e])⟩
  · intro p n y hy
    have hy' := (R.nested _ _ _ _).1 hy
    obtain ⟨x,hx,e⟩ := h.lift p n y hy'
    obtain ⟨hz,eq⟩ := rep t p n x hx
    have he := eq.trans (((R.page t p n).eq _ _ hz hy').mpr e)
    refine ⟨x,?_,(R.nested _ _ _ _).2.1 e⟩
    apply (S.cycles t p (p+1+t) n rfl _ hx).mp
    apply inj
    rw [nat,he,map_zero]
    exact (R.cycles _ _ _ _ _ _ _).mpr hy

include S R in
/-- Descend from the zero filtration step. At each column choose a late
page on which cycles come from the tower and boundaries detect membership
in the next filtration step. Exhaustion then gives the full target. -/
theorem finiteComparison (A : Target C) (D : Target T) (n : ℤ)
    (f : A.A n →+ D.A n)
    (compat : ∀ p x, f (A.f p n x) = D.f p n (M.f p n x))
    (second : PageIso M 1) : Function.Bijective f := by
  have pages (t : ℕ) (ht : 1 ≤ t) : PageIso M t := by
    induction t, ht using Nat.le_induction with
    | base => exact second
    | succ _ _ ih => exact nextPage M S R ih
  obtain ⟨a,ha⟩ := A.exhaustive n
  obtain ⟨b,hb⟩ := D.exhaustive n
  obtain ⟨c,hc⟩ := A.bounded n
  obtain ⟨d,hd⟩ := D.bounded n
  let Good := fun p : ℤ =>
    (∀ x, f (A.f p n x) = 0 → A.f p n x = 0) ∧
    ∀ y, ∃ x, f (A.f p n x) = D.f p n y
  have step (p : ℤ) (ih : Good (p+1)) : Good p := by
    obtain ⟨N,hN⟩ := (prove_convergence C S A p n).2
    let t := N + (p-a).toNat + (p-b).toNat + 1
    have iso := pages t (by unfold t; omega)
    have l := (ha (p-t) (by unfold t; omega)).1
    have r := (hb (p-t) (by unfold t; omega)).1
    constructor
    · intro x e
      rw [compat] at e
      have h := (D.stableB r (M.f p n x)).mpr (by rw [e]; exact AddSubgroup.zero_mem _)
      rw [← M.cj] at h
      obtain ⟨w,hw⟩ := (A.stableB l x).mp (iso.reflect p n _ (Bj x) h)
      rw [← hw]
      exact ih.1 w (by rw [hw,compat,e])
    · intro y
      obtain ⟨v,hv,hv'⟩ := iso.lift p n _ (Bj y)
      obtain ⟨x,rfl⟩ := ((hN t (by unfold t; omega)).1 _).mp hv
      rw [M.cj,← map_sub,D.stableB r] at hv'
      obtain ⟨w,hw⟩ := hv'
      obtain ⟨u,hu⟩ := ih.2 w
      refine ⟨x - i C p n u,?_⟩
      rw [map_sub,A.compat,map_sub,hu,hw,map_sub,compat,sub_sub_cancel]
  have all (m : ℕ) : Good (max c d - m) := by
    induction m with
    | zero =>
      constructor
      · intro x _
        rw [hc _ (by omega) x,map_zero]
      · intro y
        exact ⟨0,by rw [hd _ (by omega) y,map_zero,map_zero,map_zero]⟩
    | succ m ih =>
      apply step
      rwa [show max c d - ((m+1 : ℕ) : ℤ) + 1 = max c d - m by omega]
  let m := (max c d - min a b).toNat
  have good := all m
  have left := (ha (max c d - m) (by unfold m; omega)).2
  have right := (hb (max c d - m) (by unfold m; omega)).2
  constructor
  · intro x y e
    obtain ⟨v,hv⟩ := left (x-y)
    exact sub_eq_zero.mp (hv.symm.trans (good.1 v (by rw [hv,map_sub,e,sub_self])))
  · intro y
    obtain ⟨w,rfl⟩ := right y
    obtain ⟨v,hv⟩ := good.2 w
    exact ⟨_,hv⟩
end Comparison

section Cap
open PDSpec LocalSpec
variable {X : TopCat.{u}} {C T : Couple.{u}} (M : Comparison C T)
  {n : ℕ} (z : cycles (X := X) ∅ n)


/-- Use duality with the coefficient system of each bidegree. If one column
is negative, the opposite degree exceeds the formal dimension. -/
theorem pageOfCap (pd : orientedSpace.{u,u} X n (PDSpec.cls z))
    (coords : ∀ p i, CollapseCap.Coordinates M z p i) : PageIso M 1 := by
  constructor
  · intro p i x hx h
    let K := coords p i
    have dual := (pd z rfl K.L).1
    by_cases hp : p < 0
    · exact K.coNeg hp x hx
    obtain ⟨a,ha,ea⟩ := K.coRep (by omega) x hx
    apply K.coZero x a ea
    by_cases hn : (n : ℤ) < p
    · exact (dual.2 _ (by omega : n < p.toNat)).1 a ha
    have e : p.toNat + ((n : ℤ)-p).toNat = n := by omega
    exact ((dual.1 _ _ e).1 a ha).2.mp
      ((K.chZero _ _ (K.formula e x a hx ha ea)).mpr h)
  · intro p i y hy
    let K := coords p i
    have dual := (pd z rfl K.L).1
    suffices B T 1 p i y ∨ (∃ x, Z C 1 p i x ∧ B T 1 p i (y - M.g p i x)) by
      rcases this with h|⟨x,hx,h⟩
      · exact ⟨0,Zzero,by rw [map_zero]; exact Bsub Bzero h⟩
      · exact ⟨x,hx,by simpa using Bsub (Bzero (C := T) (t := 1) (p := p) (n := i)) h⟩
    by_cases hn : (n : ℤ) < p
    · exact .inl (K.chNeg hn y hy)
    obtain ⟨c,hc,ec⟩ := K.chRep (by omega) y hy
    by_cases hp : p < 0
    · exact .inl ((K.chZero y c ec).mp
        ((dual.2 _ (by omega : n < ((n : ℤ)-p).toNat)).2 c hc))
    have e : p.toNat + ((n : ℤ)-p).toNat = n := by omega
    obtain ⟨a,ha,eq⟩ := (dual.1 _ _ e).2 c hc
    obtain ⟨x,hx,ex⟩ := K.realize (by omega) a ha
    exact .inr ⟨x,hx,K.chEq _ _ _ _ ec (K.formula e x a hx ha ex) eq⟩
end Cap

section Translation
variable (T : Couple.{u}) (n : ℤ)

open CollapseComparison (translate)

/-- Carry the target maps and the finite bounds through the same shift
as the Thom couple. -/
def translateTarget (D : Target T) : Target (translate T n) where
  A i := D.A (i-n)
  f p i := D.f (p-n) (i-n)
  compat p i := by
    have aux (q : ℤ) (e : q = p-n+1) : ∀ x : T.D q (i-n),
        D.f (p-n) (i-n) ((T.i (p-n) q (i-n) e).hom x) = D.f q (i-n) x := by
      subst q
      exact D.compat _ _
    exact aux (p+1-n) (by omega)
  exhaustive i := by
    obtain ⟨a,h⟩ := D.exhaustive (i-n)
    exact ⟨a+n,fun p hp => h (p-n) (by omega)⟩
  bounded i := by
    obtain ⟨a,h⟩ := D.bounded (i-n)
    exact ⟨a+n,fun p hp => h (p-n) (by omega)⟩

open PDSpec in
theorem compareCap {X : TopCat.{u}} {d : ℕ} {C : Couple.{u}}
    (A : Target C) (D : Target T)
    (M : Comparison C (translate T d))
    (z : cycles (X := X) ∅ d) (pd : orientedSpace.{u,u} X d (PDSpec.cls z))
    (coordinates : ∀ p i, CollapseCap.Coordinates M z p i)
    (f : A.A 0 →+ D.A (0-d))
    (compat : ∀ p x, f (A.f p 0 x) = D.f (p-d) (0-d) (M.f p 0 x)) :
    Function.Bijective f := by
  obtain ⟨S⟩ := (prove_construction C).2.2
  obtain ⟨R⟩ := (prove_construction (translate T d)).2.2
  exact finiteComparison M S R A (translateTarget T d D) 0 f compat
    (pageOfCap M z pd coordinates)
end Translation

section Evaluation
open ThomFamily FibreEvaluationSpec CollapseDualitySpec P202.Cellular
open CollapseComparison (Geometric)
open CellPages.SectionIncidence (bare)

variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}

/-- The representative law determines the function on all stable classes.
Raise the section to a height representing the collapse and use uniqueness
of the reduction maps on the generators of the Thom quotient. -/
theorem evaluates_unique {D E : Sectioned X} {d : ℕ} {a : classes D d}
    {f g : Stable D E ∅ → classes E d}
    (hf : evaluates D E d a f) (hg : evaluates D E d a g) : f = g := by
  obtain ⟨r,s,H⟩ := hf
  obtain ⟨r',s',K⟩ := hg
  funext x
  let O := FibreEvaluation.Towers.ops.{u}
  obtain ⟨m,_,h,hx⟩ := FibreFilteredPairing.late O D E x 0
  obtain ⟨j,hj,v,hv⟩ := FibreFilteredPairing.late O (sphere d) (FilteredPairing.R D) a m
  obtain ⟨h',he⟩ := FibreFilteredPairing.StablePair.sync O m h j hj
  obtain ⟨w,hw,ef⟩ := H j h' v hv
  obtain ⟨w',hw',eg⟩ := K j h' v hv
  have eq : w = w' := by
    apply FibreFilteredPairing.reducedExt r j
    intro z
    rw [hw,FibreFilteredPairing.reduction_unique r r',hw',
      FibreFilteredPairing.reduction_unique s s']
  rw [hx,he,ef,eg,eq]

variable [CWStructure X]

/-- Conjugate the actual evaluation homomorphism by the presentation
equivalences in the geometric comparison. Its square identifies this
conjugate with the map on the two filtered targets. -/
theorem dualityOfComparison {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a) (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (coords : ∀ r i, CollapseCap.Coordinates G.M w r i) :
    Function.Bijective G.F := by
  let _ := G.O.group (bare p l) (bare q k) ∅
  let _ := G.O.group (sphere (n+k+l)) (FilteredPairing.R (bare q k)) ∅
  let f := G.t.symm.toAddMonoidHom.comp (G.F.comp G.s.toAddMonoidHom)
  have hf := compareCap G.T.couple G.S.T G.T.target G.M w pd coords f (by
    intro r x
    exact G.t.symm_apply_eq.mpr (G.square r x))
  have e : (fun x => G.t (f (G.s.symm x))) = G.F := by
    funext x
    exact (G.t.apply_symm_apply (G.F (G.s (G.s.symm x)))).trans
      (congrArg G.F (G.s.apply_symm_apply x))
  rw [← e]
  exact G.t.bijective.comp (hf.comp G.s.symm.bijective)

/-- A surjection on top homology gives a signed fundamental cycle. Use
that same cycle and the same geometric comparison throughout. -/
theorem duality : CollapseDualitySpec.duality.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D E a ha
  obtain ⟨⟨C,hC⟩,norm⟩ := CollapseOrientation.normalization n z h p k hp op
  obtain ⟨w,hw,pd,hn⟩ := (norm C l a).2 ha
  obtain ⟨G⟩ := CollapseComparison.geometric n z h p q k l hp hq op oq a
  have rows := (CollapseCap.capCoordinates n z h p q k l hp hq op oq C hC a w hw pd hn G).2
  exact ⟨G.F,G.evaluates,dualityOfComparison G w pd (fun r i => (rows r i).choose)⟩

/-- In particular, when the ordinary Thom image of the sphere generator
is the prescribed fundamental class, the concrete map h ↦ T(h) a is
bijective. No choice of a sign or of a new collapse is required. -/
theorem normalizedDuality [ConnectedSpace X]
    (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)
    (C : CollapseOrientationSpec.Data (CollapseOrientationSpec.bundle n z h p k hp op) n)
    (a : classes (bare p l) (n+k+l)) (ha : CollapseOrientation.Normalized C l a z) :
    Function.Bijective (CollapseComparison.evaluate (bare p l) (bare q k) (n+k+l) a) := by
  have onto := ((CollapseOrientation.normalization n z h p k hp op).2 C l a).1 ha
  obtain ⟨f,hf,bf⟩ := duality n z h p q k l hp hq op oq a onto
  rw [evaluates_unique hf (CollapseComparison.evaluate_formula _ _ _ a)] at bf
  exact bf

end Evaluation
end IndexGeometry.TOP08.CollapseDuality
