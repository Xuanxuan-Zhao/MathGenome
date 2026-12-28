import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Group.Torsion

noncomputable section
namespace Top04.Bockstein
universe u
variable {G : ℤ → Type u} [∀ n, AddCommGroup (G n)]

abbrev Diff (A : ℤ → Type u) [∀ n, AddCommGroup (A n)] :=
  ∀ n, A n →+ A (n+1)

def Square (d : Diff G) := ∀ n x, d (n+1) (d n x) = 0

def incoming (d : Diff G) (n : ℤ) : AddSubgroup (G n) :=
  Int.sub_add_cancel n 1 ▸ (d (n-1)).range -- transport

abbrev H (d : Diff G) (n : ℤ) :=
  (d n).ker ⧸ (incoming d n).comap (d n).ker.subtype

abbrev proj (d : Diff G) (n : ℤ) : (d n).ker →+ H d n :=
  QuotientAddGroup.mk' _

abbrev cl (d : Diff G) (n : ℤ) (x : G n) (h : d n x = 0) : H d n :=
  proj d n ⟨x,h⟩

def mult (p : ℕ) (A : Type u) [AddCommGroup A] : A →+ A :=
  AddMonoidHom.mk' (fun x => p • x) (fun x y => nsmul_add x y p)

abbrev Mod (p : ℕ) (A : Type u) [AddCommGroup A] := A ⧸ (mult p A).range
abbrev red (p : ℕ) {A : Type u} [AddCommGroup A] : A →+ Mod p A :=
  QuotientAddGroup.mk' _

def bar (p : ℕ) (d : Diff G) : Diff (fun n => Mod p (G n)) :=
  fun n => QuotientAddGroup.lift _ ((red p).comp (d n)) (by
    rintro _ ⟨x,rfl⟩
    change red p (d n (p • x)) = 0
    rw [map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨d n x,rfl⟩)

structure Couple (D E : ℤ → Type u) [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (E n)] where
  i : ∀ n, D n →+ D n
  j : ∀ n, D n →+ E n
  k : ∀ n, E n →+ D (n+1)
  ij : ∀ n x, j n x = 0 ↔ ∃ y, i n y = x
  jk : ∀ n x, k n x = 0 ↔ ∃ y, j n y = x
  ki : ∀ n x, i (n+1) x = 0 ↔ ∃ y, k n y = x

variable {D E : ℤ → Type u} [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (E n)]

def Couple.d (c : Couple D E) : Diff E := fun n => (c.j (n+1)).comp (c.k n)

def Derived (c : Couple D E) : Prop :=
  Square c.d ∧
  ∃ b : Couple (fun n => ↥(c.i n).range) (H c.d),
    (∀ n x, (b.i n x).val = c.i n x.val) ∧
    (∀ n x, ∃ h, b.j n ((c.i n).rangeRestrict x) = cl c.d n (c.j n x) h) ∧
    (∀ n x h, (b.k n (cl c.d n x h)).val = c.k n x)

def Derivation : Prop :=
  ∀ (D E : ℤ → Type u) [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (E n)]
    (c : Couple D E), Derived c

def First : Prop :=
  ∀ (G : ℤ → Type u) [∀ n, AddCommGroup (G n)] [∀ n, IsAddTorsionFree (G n)]
    (d : Diff G), Square d → ∀ p : ℕ, p.Prime →
    Square (bar p d) ∧
    (∀ n, Function.Injective (mult p (G n)) ∧ Function.Surjective (red p (A := G n)) ∧
      (∀ x : G n, red p x = 0 ↔ ∃ y, p • y = x) ∧
      (∀ x, bar p d n (red p x) = red p (d n x)) ∧
      (∀ x, d n (p • x) = p • d n x)) ∧
    ∃ c : Couple (H d) (H (bar p d)), Derived c ∧
      (∀ n x, c.i n x = p • x) ∧
      (∀ n x h, ∃ h', c.j n (cl d n x h) = cl (bar p d) n (red p x) h') ∧
      (∀ n (z : Mod p (G n)) (hz : bar p d n z = 0) (x : G n), red p x = z →
        ∃ y : G (n+1), d n x = p • y ∧ (∀ w, d n x = p • w → w = y) ∧
          ∃ hy hr, c.k n (cl (bar p d) n z hz) = cl d (n+1) y hy ∧
            c.d n (cl (bar p d) n z hz) = cl (bar p d) (n+1) (red p y) hr)

end Top04.Bockstein
