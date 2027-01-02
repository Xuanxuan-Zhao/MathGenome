import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_3
import Mathlib.Data.Int.Interval
noncomputable section
namespace IndexGeometry.TOP08.BasedComplex
open KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C : BasedComplex G}

abbrev torsion : ValueType.{u} := @value

private theorem sectionOf (i : ℤ) [Module.Projective ℤ[G] (C.B i)] :
    ∃ t : C.B i →ₗ[ℤ[G]] C.V (i+1), ∀ x, C.d i (t x) = x.val := by
  obtain ⟨t,ht⟩ := (C.bd i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  exact ⟨t, fun x => congrArg Subtype.val (DFunLike.congr_fun ht x)⟩

private theorem step (i : ℤ) [Module.Projective ℤ[G] (C.B i)] :
    Module.Projective ℤ[G] (C.B (i+1)) := by
  obtain ⟨t,ht⟩ := sectionOf (C := C) i
  let f := LinearMap.id - t ∘ₗ C.bd i
  have hf : ∀ x, f x ∈ C.B (i+1) := by
    intro x
    unfold B
    rw [← C.exactAt, LinearMap.mem_ker]
    change C.d i (x - t (C.bd i x)) = 0
    rw [map_sub, ht]
    exact sub_self _
  apply Module.Projective.of_split (C.B (i+1)).subtype (f.codRestrict _ hf)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val - t (C.bd i x.val) = x.val
  have h : C.bd i x.val = 0 := by
    apply Subtype.ext
    exact LinearMap.mem_ker.mp ((C.exactAt i).symm ▸ (show x.val ∈ LinearMap.range (C.d (i+1)) from x.property))
  rw [h, map_zero, sub_zero]

theorem projectiveBoundary : ProjectiveSpec.{u} := by
  intro G _ C i
  obtain ⟨l,_,hb⟩ := C.bounded
  have base (j : ℤ) (hj : j < l) : Module.Projective ℤ[G] (C.B j) := by
    apply Module.Projective.of_split (C.B j).subtype 0
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext k
    have := k.isLt
    have := hb j (.inl hj)
    omega
  by_cases h : i < l
  · exact base i h
  have aux (n : ℕ) : Module.Projective ℤ[G] (C.B (l-1+n)) := by
    induction n with
    | zero => exact base _ (by omega)
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _
  have he : l-1+((i-l+1).toNat : ℤ) = i := by omega
  exact he ▸ aux (i-l+1).toNat

theorem hasSplit : SplitSpec.{u} := by
  intro G _ C
  have : ∀ i, Module.Projective ℤ[G] (C.B i) := projectiveBoundary C
  choose t ht using fun i => sectionOf (C := C) i
  exact ⟨⟨t,ht⟩⟩

variable (L : C.Split)
private theorem project_succ (i : ℤ) (x : C.V (i+1)) :
    (L.project (i+1) x).val = x - L.lift i (C.bd i x) := by
  suffices ∀ j (h : j+1 = i+1), ((h ▸ L.projectNext j : C.V (i+1) →ₗ[ℤ[G]] C.B (i+1)) x).val = x - L.lift i (C.bd i x) from this _ (by exact sub_add_cancel (i+1) 1)
  intro j h
  obtain rfl : j = i := by omega
  rfl

private theorem S_succ (x : C.Total) (i : ℤ) :
    L.S x (i+1) = L.lift i (L.project i (x i)) := by
  suffices ∀ j (h : j+1 = i+1), L.raise j (i+1) h (x j) = L.lift i (L.project i (x i)) from this _ (sub_add_cancel (i+1) 1)
  intro j h
  obtain rfl : j = i := by omega
  rfl


private theorem on_boundary (i : ℤ) (b : C.B i) : L.project i b.val = b := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  have h : C.bd j b.val = 0 := by
    apply Subtype.ext
    apply LinearMap.mem_ker.mp
    rw [C.exactAt]
    exact b.property
  apply Subtype.ext
  rw [project_succ, h, map_zero, sub_zero]

private theorem d_apply (x : C.Total) (i : ℤ) : C.D x i = C.d i (x (i+1)) := rfl

theorem contraction : ContractSpec.{u} := by
  intro G _ C L x
  constructor
  · funext i
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
    rw [Pi.add_apply, d_apply, S_succ, L.right, project_succ, S_succ]
    change _ + L.lift j (L.project j (C.bd j (x (j+1))).val) = _
    rw [on_boundary, sub_add_cancel]
  · funext i
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1+1 := ⟨i-2, by omega⟩
    rw [S_succ, S_succ]
    have h (b : C.B j) : L.project (j+1) (L.lift j b) = 0 := by
      apply Subtype.ext
      have hb : C.bd j (L.lift j b) = b := Subtype.ext (L.right j b)
      rw [project_succ, hb, sub_self]
      rfl
    rw [h, map_zero]
    rfl

private theorem invol (x : C.Total) : (C.D + L.S) ((C.D + L.S) x) = x := by
  have dd : C.D (C.D x) = 0 := by
    funext i
    rw [d_apply, d_apply]
    apply LinearMap.mem_ker.mp
    rw [C.exactAt]
    exact ⟨_,rfl⟩
  simp only [LinearMap.add_apply, map_add, dd, (contraction L x).2, zero_add, add_zero]
  rw [add_comm]
  exact (contraction L x).1

private theorem read_put (p : Bool) (x : C.Coord p) : C.read p (C.put p x) = x := by
  funext k
  change C.put p x (C.order p k).1.val (C.order p k).2 = _
  simp [put, (C.order p k).1.property]
  exact congrArg x ((C.order p).symm_apply_apply k)

private theorem put_off (p : Bool) (x : C.Coord p) (i : ℤ)
    (h : i % 2 ≠ (if p then 1 else 0)) : C.put p x i = 0 := by
  funext j
  simp [put,h]

private theorem put_read (p : Bool) (x : C.Total)
    (hx : ∀ i : ℤ, i % 2 ≠ (if p then 1 else 0) → x i = 0) :
    C.put p (C.read p x) = x := by
  funext i j
  by_cases h : i % 2 = (if p then 1 else 0)
  · simp [put, read, h]
    rw [Equiv.apply_symm_apply]
  · rw [put_off p _ i h, hx i h]

theorem parityInverse : InverseSpec.{u} := by
  intro G _ C L p x
  refine ⟨invol L _, put_read (!p) ((C.D + L.S) (C.put p x)) ?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  have h₁ : j % 2 ≠ (if p then 1 else 0) := by cases p <;> simp at * <;> omega
  have h₂ : (j+1+1) % 2 ≠ (if p then 1 else 0) := by cases p <;> simp at * <;> omega
  rw [LinearMap.add_apply, Pi.add_apply, d_apply, S_succ, put_off p x _ h₁,
    put_off p x _ h₂, map_zero, map_zero, map_zero, add_zero]

private theorem mutual_of_comp (f : C.Coord true →ₗ[ℤ[G]] C.Coord false)
    (g : C.Coord false →ₗ[ℤ[G]] C.Coord true)
    (h : ∀ x, g (f x) = x) (k : ∀ x, f (g x) = x) :
    Mutual f.toMatrixRight' g.toMatrixRight' := by
  have a : g ∘ₗ f = LinearMap.id := LinearMap.ext h
  have b : f ∘ₗ g = LinearMap.id := LinearMap.ext k
  unfold Mutual
  rw [← LinearMap.toMatrixRight'_comp, ← LinearMap.toMatrixRight'_comp, a, b,
    LinearMap.toMatrixRight'_id, LinearMap.toMatrixRight'_id]
  exact ⟨rfl,rfl⟩
  
private theorem ranks {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ[G]}
    {B : Matrix (Fin m) (Fin n) ℤ[G]} (h : Mutual A B) : n = m := by
  let ε := (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom
  apply (invariantBasisNumber_iff_matrix.mp (inferInstance : InvariantBasisNumber ℤ))
    n m (A.map ε) (B.map ε)
  · rw [← Matrix.map_mul, h.1]
    simp
  · rw [← Matrix.map_mul, h.2]
    simp

theorem matrixInverse : MatrixSpec.{u} := by
  intro G _ C L
  suffices h : Mutual (L.mat true) (L.mat false) from ⟨h,ranks h⟩
  apply mutual_of_comp (C := C) (C.blockMap (C.D + L.S) true) (C.blockMap (C.D + L.S) false)
  · intro x
    change C.read true ((C.D + L.S) (C.put (!true) (C.blockMap (C.D + L.S) true x))) = x
    rw [(parityInverse L true x).2, invol, read_put]
  · intro x
    change C.read false ((C.D + L.S) (C.put (!false) (C.blockMap (C.D + L.S) false x))) = x
    rw [(parityInverse L false x).2, invol, read_put]

private theorem makeUnit {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ[G]}
    {B : Matrix (Fin m) (Fin n) ℤ[G]} (e : n = m) (h : Mutual A B) :
    ∃ U : FiniteGL ℤ[G] n, U.val = square e A := by
  subst m
  exact ⟨⟨A,B,h.1,h.2⟩,rfl⟩

theorem hasPresentation : PresentSpec.{u} := by
  intro G _ C L
  obtain ⟨h,e⟩ := matrixInverse L
  obtain ⟨U,hU⟩ := makeUnit e h
  exact ⟨⟨e,U,hU⟩⟩

private theorem inverseClass {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ[G]}
    {B : Matrix (Fin m) (Fin n) ℤ[G]} (e : n = m) (h : Mutual A B)
    (U : FiniteGL ℤ[G] n) (hu : U.val = square e A) :
    ∃ V : FiniteGL ℤ[G] m, V.val = square e.symm B ∧ classOf U = -classOf V := by
  subst m
  let W : FiniteGL ℤ[G] n := ⟨A,B,h.1,h.2⟩
  have eq : U = W := Units.ext hu
  rw [eq]
  refine ⟨W⁻¹,rfl,?_⟩
  unfold classOf Wh.ofStable
  rw [map_inv, map_inv, map_inv]
  exact (neg_neg _).symm

private theorem top_zero (q : ℤ) (h : C.Two q) (p : Bool)
    (hp : (q+1) % 2 = (if p then 1 else 0)) :
    C.blockMap (C.D + L.S) p = C.blockMap C.D p := by
  apply LinearMap.ext
  intro x
  have hs : L.S (C.put p x) = 0 := by
    funext i
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    rw [S_succ]
    by_cases hj : j = q+1
    · funext k
      have := k.isLt
      have := h (j+1) (by omega) (by omega)
      omega
    have hz : C.put p x j = 0 := by
      by_cases he : j = q
      · exact put_off p x j (by omega)
      funext k
      have := k.isLt
      have := h j he hj
      omega
    rw [hz,map_zero,map_zero]
    rfl
  simp only [blockMap, LinearMap.comp_apply, LinearMap.add_apply, hs, add_zero]

theorem adjacentSign : SignSpec.{u} := by
  intro G _ C L P q h
  split
  · refine ⟨P.unit,?_,rfl⟩
    rw [P.forward]
    unfold Split.mat
    rw [top_zero L q h true (by simp; omega)]
  · obtain ⟨V,hV,hc⟩ := inverseClass P.ranks (matrixInverse L).1 P.unit P.forward
    refine ⟨V,?_,hc⟩
    rw [hV]
    unfold Split.mat
    rw [top_zero L q h false (by simp; omega)]

/-- Evaluate using choices supplied by the existence theorems. -/
def chosenTorsion (C : BasedComplex G) : Wh G :=
  let L := Classical.choice (hasSplit C)
  torsion L (Classical.choice (hasPresentation L))

private abbrev Indices (r : ℤ → ℕ) (p : Bool) :=
  Σ i : {i : ℤ // i % 2 = (if p then 1 else 0)}, Fin (r i)

private theorem finiteIndices (r : ℤ → ℕ)
    (hb : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0) (p : Bool) :
    Finite (Indices r p) := by
  obtain ⟨l,h,b⟩ := hb
  have inside (x : Indices r p) : x.1.val ∈ Set.Icc l h := by
    rw [Set.mem_Icc]
    have hx := x.2.isLt
    by_contra hn
    have := b x.1.val (by omega)
    omega
  let f : Indices r p → Σ i : Set.Icc l h, Fin (r i) :=
    fun x => ⟨⟨x.1.val, inside x⟩, x.2⟩
  apply Finite.of_injective f
  rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ e
  have he : i = j := congrArg (fun a => a.1.val) e
  subst j
  exact congrArg (fun z => Sigma.mk (β := fun a : {i : ℤ // i % 2 =
    (if p then 1 else 0)} => Fin (r a)) ⟨i,hi⟩ z) (eq_of_heq (Sigma.mk.inj e).2)

/-- Boundedness gives finite parity bases even when no enumerations are supplied. -/
def ofBounded (r : ℤ → ℕ) (hb : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0)
    (d : ∀ i : ℤ, (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (he : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1))) :
    BasedComplex G := by
  letI ft (p : Bool) : Fintype (Indices r p) :=
    @Fintype.ofFinite _ (finiteIndices r hb p)
  exact ⟨r,hb,d,he,fun p => Fintype.card (Indices r p),
    fun p => (Fintype.equivFin (Indices r p)).symm⟩

end IndexGeometry.TOP08.BasedComplex
