import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells

noncomputable section
open Classical Convexity
open P202Specs.SingularChains (face simplexEquiv boundary)
namespace IndexGeometry.TOP08.SerreJoin
open DualCells
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
variable {i j n m l : ℕ}

def pull (f : Fin (m+1) → Fin (n+1)) (s : S Y n) : S Y m :=
  (simplexEquiv (TopCat.of Y) m).symm ((eval s).comp ⟨StdSimplex.map f, by fun_prop⟩)

lemma eval_pull (f : Fin (m+1) → Fin (n+1)) (s : S Y n) (x : D m) :
    eval (pull f s) x = eval s (StdSimplex.map f x) := by
  unfold pull eval
  rw [Equiv.apply_symm_apply]
  rfl

lemma pull_pull (f : Fin (m+1) → Fin (n+1)) (g : Fin (l+1) → Fin (m+1)) (s : S Y n) :
    pull g (pull f s) = pull (f ∘ g) s := by
  apply (simplexEquiv (TopCat.of Y) l).injective
  ext x
  change eval _ x = eval _ x
  rw [eval_pull,eval_pull,eval_pull,StdSimplex.map_comp]

def left (i j : ℕ) (a : Fin (i+1)) : Fin (i+j+1+1) := ⟨a,by omega⟩
def right (i j : ℕ) (a : Fin (j+1)) : Fin (i+j+1+1) := ⟨i+1+a.val,by omega⟩
def skipVertex {n m : ℕ} (e : m = n+1) (a : ℕ) (x : Fin n) : Fin m :=
  ⟨if x.val < a then x.val else x.val+1,by split <;> omega⟩
def delH (j : ℕ) (a : Fin (i+2)) : Fin (i+j+1+1) → Fin (i+1+j+1+1) :=
  skipVertex (by omega) a.val
def delV (i : ℕ) (a : Fin (j+2)) : Fin (i+j+1+1) → Fin (i+(j+1)+1+1) :=
  skipVertex (by omega) (i+1+a.val)
def dup (i j : ℕ) (x : Fin (i+1+j+1+1)) : Fin (i+j+1+1) :=
  ⟨if x.val ≤ i+1 then x.val else x.val-1,by split <;> omega⟩
def start (j : ℕ) (x : Fin (0+j+1+1)) : Fin (j+1) := ⟨x.val-1,by omega⟩

structure Simplex (R : C(P,Y)) (i j : ℕ) where
  τ : S P j
  θ : S Y (i+j+1)
  back : ∀ x : D j, eval θ (StdSimplex.map (right i j) x) = R (eval τ x)

variable {R : C(P,Y)}
namespace Simplex
def σ (s : Simplex R i j) := pull (left i j) s.θ

def hFace (a : Fin (i+2)) (s : Simplex R (i+1) j) : Simplex R i j where
  τ := s.τ
  θ := pull (delH j a) s.θ
  back x := by
    have e : delH j a ∘ right i j = right (i+1) j := by
      funext t; apply Fin.ext; simp only [Function.comp_apply,delH,skipVertex,right]; split <;> omega
    rw [eval_pull, ← StdSimplex.map_comp,e,s.back]

def vFace (a : Fin (j+2)) (s : Simplex R i (j+1)) : Simplex R i j where
  τ := face a s.τ
  θ := pull (delV i a) s.θ
  back x := by
    have e : delV i a ∘ right i j = right i (j+1) ∘ a.succAbove := by
      funext t; apply Fin.ext
      simp only [Function.comp_apply,delV,skipVertex,right,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
    rw [eval_pull, ← StdSimplex.map_comp,e,StdSimplex.map_comp,s.back]
    rfl

def extra (s : Simplex R i j) : Simplex R (i+1) j where
  τ := s.τ
  θ := pull (dup i j) s.θ
  back x := by
    have e : dup i j ∘ right (i+1) j = right i j := by
      funext t; apply Fin.ext; simp only [Function.comp_apply,dup,right]; split <;> omega
    rw [eval_pull, ← StdSimplex.map_comp,e,s.back]

def seed (R : C(P,Y)) (t : S P j) : Simplex R 0 j where
  τ := t
  θ := pull (start j) ((simplexEquiv (TopCat.of Y) j).symm (R.comp (eval t)))
  back x := by
    have e : start j ∘ right 0 j = id := by
      funext u; apply Fin.ext; simp only [Function.comp_apply,start,right,id]; omega
    rw [eval_pull, ← StdSimplex.map_comp,e,StdSimplex.map_id]
    unfold eval
    rw [Equiv.apply_symm_apply]
    rfl
end Simplex
open Simplex
variable (R : C(P,Y)) (B : Set P)
abbrev Kept (i j : ℕ) := {s : Simplex R i j // ¬ inside B s.τ}
abbrev J (i j : ℕ) := Kept R B i j →₀ ℤ
variable {R}
def gen (s : Simplex R i j) : J R B i j :=
  if ht : inside B s.τ then 0 else Finsupp.single ⟨s,ht⟩ 1

def extend {A G : Type} [AddCommGroup G] (f : A → G) : (A →₀ ℤ) →+ G :=
  Finsupp.liftAddHom fun a => zmultiplesHom G (f a)

variable (R)
def h (i j : ℕ) : J R B (i+1) j →+ J R B i j :=
  extend fun s => ∑ a : Fin (i+2), (-1 : ℤ)^a.val • gen B (hFace a s.val)
def v (i j : ℕ) : J R B i (j+1) →+ J R B i j :=
  extend fun s => (-1 : ℤ)^i • ∑ a : Fin (j+2), (-1 : ℤ)^a.val • gen B (vFace a s.val)
def ε (j : ℕ) : J R B 0 j →+ ZChain P j :=
  extend fun s => Finsupp.single s.val.τ 1
abbrev bd (P : Type) [TopologicalSpace P] (j : ℕ) : ZChain P (j+1) →ₗ[ℤ] ZChain P j :=
  boundary ℤ ℤ (TopCat.of P) j

namespace Expected
def signature {α : Sort u} (_ : α) := α
abbrev SimplexValue := @SerreJoin.Simplex
def SimplexType := signature (@SerreJoin.Simplex)
def σType := signature (@SerreJoin.Simplex.σ)
def hFaceType := signature (@SerreJoin.Simplex.hFace)
def vFaceType := signature (@SerreJoin.Simplex.vFace)
def extraType := signature (@SerreJoin.Simplex.extra)
def seedType := signature (@SerreJoin.Simplex.seed)
def leftType := signature (@SerreJoin.left)
def rightType := signature (@SerreJoin.right)
def JType := signature (@SerreJoin.J)
def genType := signature (@SerreJoin.gen)
def hType := signature (@SerreJoin.h)
def vType := signature (@SerreJoin.v)
def εType := signature (@SerreJoin.ε)
def hh : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ i j x, h R B i j (h R B (i+1) j x) = 0
def vv : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ i j x, v R B i j (v R B i (j+1) x) = 0
def hv : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ i j x, h R B i j (v R B (i+1) j x) + v R B i j (h R B i (j+1) x) = 0
def onto : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ j z, ∃ y, supported B (ε R B j y - z)
def horizontal : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ j y, ε R B j (h R B 0 j y) = 0
def vertical : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ j y, supported B (ε R B j (v R B 0 j y) - bd P j (ε R B (j+1) y))
def exact₀ : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ j y, supported B (ε R B j y) → ∃ z, h R B 0 j z = y
def exactS : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ i j y, h R B i j y = 0 → ∃ z, h R B (i+1) j z = y
def gen_zero : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ {i j} (s : Simplex R i j), inside B s.τ → gen B s = 0
def expansion : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ {i j} (x : J R B i j), x = ∑ s ∈ x.support, x s • gen B s.val
def h_gen : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ {i j} (s : Simplex R (i+1) j), h R B i j (gen B s) = ∑ a : Fin (i+2), (-1 : ℤ)^a.val • gen B (hFace a s)
def v_gen : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ {i j} (s : Simplex R i (j+1)), v R B i j (gen B s) = (-1 : ℤ)^i • ∑ a : Fin (j+2), (-1 : ℤ)^a.val • gen B (vFace a s)
def ε_gen : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) (B : Set P), ∀ {j} (s : Simplex R 0 j), ε R B j (gen B s) = if inside B s.τ then 0 else Finsupp.single s.τ 1
def h_h : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)), ∀ {i j} (s : Simplex R (i+2) j) (a b : Fin (i+2)), b ≤ a → hFace a (hFace b.castSucc s) = hFace b (hFace a.succ s)
def v_v : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)), ∀ {i j} (s : Simplex R i (j+2)) (a b : Fin (j+2)), b ≤ a → vFace a (vFace b.castSucc s) = vFace b (vFace a.succ s)
def h_v : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)), ∀ {i j} (s : Simplex R (i+1) (j+1)) (a : Fin (i+2)) (b : Fin (j+2)), hFace a (vFace b s) = vFace b (hFace a s)
def σ_h : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)), ∀ {i j} (s : Simplex R (i+1) j) (a : Fin (i+2)), (hFace a s).σ = face a s.σ
def σ_v : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)), ∀ {i j} (s : Simplex R i (j+1)) (a : Fin (j+2)), (vFace a s).σ = s.σ
end Expected
end IndexGeometry.TOP08.SerreJoin
