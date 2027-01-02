import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.D01.Trace
open StableData.Spec Star.Spec StableOperations Groups ProjectionNormal Algebra GrothendieckAddGroup
open scoped ComplexOrder
universe u
set_option maxHeartbeats 1000000
variable {C : Type u} [CStarAlgebra C] {m n : ℕ}

def matrixTrace (t : C →ₗ[ℂ] ℂ) (x : M C n) := ∑ i, t (x i i)

variable (t : C →ₗ[ℂ] ℂ)

lemma blocksTrace (x : M C m) (y : M C n) :
    matrixTrace t (B x y) = matrixTrace t x + matrixTrace t y := by
  unfold matrixTrace
  rw [← Equiv.sum_comp finSumFinEquiv (fun i => t (B x y i i)), Fintype.sum_sum_type]
  simp

lemma zeroTrace : matrixTrace t (0 : M C n) = 0 := by
  simp [matrixTrace]

lemma padTrace (x : M C m) (h : m ≤ n) :
    matrixTrace t (zeroPad C h x) = matrixTrace t x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change matrixTrace t ((projTheory C).pad h x) = _
  rw [Theory.pad_add,blocksTrace]
  change matrixTrace t x + matrixTrace t (0 : M C k) = _
  rw [zeroTrace,add_zero]

lemma cyclic (ht : ∀ a b, t (a*b) = t (b*a)) (x y : M C n) :
    matrixTrace t (x*y) = matrixTrace t (y*x) := by
  simp only [matrixTrace,CStarMatrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ht _ _

lemma positive (hp : ∀ a, 0 ≤ t (star a * a)) {x : M C n} (hx : Projection C x) :
    0 ≤ matrixTrace t x := by
  have e : star x * x = x := by rw [hx.1,hx.2]
  rw [← e]
  simp only [matrixTrace,CStarMatrix.mul_apply,CStarMatrix.star_apply,map_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _

variable (ht : ∀ a b, t (a*b) = t (b*a))

def onClasses : V C → ℂ :=
  Quot.lift (fun x : Projections C => matrixTrace t x.2.val) (by
    rintro x y ⟨N,h,k,w,_,a,b⟩
    rw [← padTrace t _ h,← padTrace t _ k,← a,← b]
    exact cyclic t ht _ _)

def traceHom : V C →+ ℂ where
  toFun := onClasses t ht
  map_zero' := by
    rw [← vz (C:=C) (n:=0)]
    exact zeroTrace t
  map_add' a b := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
    change onClasses t ht (v hx + v hy) = _
    rw [← vadd]
    exact blocksTrace t x y

lemma identityClass (n : ℕ) :
    v (po (C:=C) (n:=n)) = n • v (po (C:=C) (n:=1)) := by
  induction n with
  | zero =>
    rw [zero_smul,← vz (C:=C) (n:=0)]
    exact Basics.vcongr _ _ (by ext i j : 1; exact Fin.elim0 i)
  | succ n ih =>
    rw [succ_nsmul,← ih,← vadd]
    exact Basics.vcongr _ _ Bone.symm

def includeClass (C : Type u) [CStarAlgebra C] : V C →+ K0 C :=
  (Basics.kernelEquiv C).symm.toAddMonoidHom.comp of

lemma bounds (z : K0 C) :
    let j := includeClass C
    let e := j (v (po (C:=C) (n:=1)))
    ∃ k : ℕ, z - (-(k • e)) ∈ Set.range j ∧ k • e - z ∈ Set.range j := by
  let j := includeClass C
  let u₁ := v (po (C:=C) (n:=1))
  obtain ⟨w,rfl⟩ := (Basics.kernelEquiv C).symm.surjective z
  induction w using Basics.gv_ind with
  | @diff i l x y hx hy =>
    rw [map_sub]
    change ∃ k : ℕ, j (v hx) - j (v hy) - (-(k • j u₁)) ∈ Set.range j ∧
      k • j u₁ - (j (v hx) - j (v hy)) ∈ Set.range j
    have a : j (v hx) + j (v (complP hx)) = i • j u₁ := by
      rw [← map_add,complement,identityClass,map_nsmul]
    have b : j (v hy) + j (v (complP hy)) = l • j u₁ := by
      rw [← map_add,complement,identityClass,map_nsmul]
    refine ⟨i+l,⟨v hx + i • u₁ + v (complP hy),?_⟩,
      ⟨v (complP hx) + l • u₁ + v hy,?_⟩⟩
    · rw [map_add,map_add,map_nsmul,add_nsmul,← b]
      abel
    · rw [map_add,map_add,map_nsmul,add_nsmul,← a]
      abel

def pairingHom : K0 C →+ ℝ :=
  (Complex.reCLM.toLinearMap.toAddMonoidHom).comp
    ((lift (traceHom t ht)).comp (Basics.kernelEquiv C).toAddMonoidHom)

lemma pairingClass {x : M C n} (hx : Projection C x) :
    pairingHom t ht (includeClass C (v hx)) = (matrixTrace t x).re := by
  change (lift (traceHom t ht) ((Basics.kernelEquiv C)
    ((Basics.kernelEquiv C).symm (of (v hx))))).re = _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg Complex.re (DFunLike.congr_fun (lift.symm_apply_apply (traceHom t ht)) (v hx))

theorem pairing : Spec.pairing.{u} := by
  refine ⟨projectionMonoid,scalarRank,?_⟩
  intro A _
  let j := includeClass A
  refine ⟨j,?_,?_⟩
  · intro n x hx
    exact ⟨Basics.ampP (inclusion A) hx,Basics.gv_of (inclusion A) hx⟩
  have hz : (0 : K0 A) ∈ Set.range j := ⟨0,map_zero j⟩
  have ha : ∀ a ∈ Set.range j, ∀ b ∈ Set.range j, a + b ∈ Set.range j := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨x+y,map_add j x y⟩
  refine ⟨hz,ha,?_,?_,?_,?_,bounds,?_⟩
  · intro a
    change a - a ∈ Set.range j
    rw [sub_self]
    exact hz
  · intro a b c hab hbc
    have h := ha (c-b) hbc (b-a) hab
    rwa [sub_add_sub_cancel] at h
  · intro a b c
    change b + c - (a + c) ∈ Set.range j ↔ b - a ∈ Set.range j
    rw [add_sub_add_right_eq_sub]
  · change j (v (po (C:=A) (n:=1))) - 0 ∈ Set.range j
    rw [sub_zero]
    exact ⟨_,rfl⟩
  · intro s hp hs
    refine ⟨pairingHom s hs,?_,?_⟩
    · rintro _ ⟨a,rfl⟩
      obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
      change 0 ≤ pairingHom s hs (includeClass A (v hx))
      rw [pairingClass]
      exact (Complex.nonneg_iff.mp (positive s hp hx)).1
    · intro m n x y hx hy
      change (pairingHom s hs (includeClass A (v hx) - includeClass A (v hy)) : ℂ) =
        matrixTrace s x - matrixTrace s y
      have real {k} {w : M A k} (hw : Projection A w) :
          ((matrixTrace s w).re : ℂ) = matrixTrace s w :=
        Complex.ext rfl (Complex.nonneg_iff.mp (positive s hp hw)).2
      rw [map_sub,pairingClass,pairingClass,Complex.ofReal_sub,real hx,real hy]
end IndexGeometry.AN10.D01.Trace
