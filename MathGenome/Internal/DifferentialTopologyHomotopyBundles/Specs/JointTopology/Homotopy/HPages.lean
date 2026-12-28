import Mathlib.GroupTheory.QuotientGroup.Basic

namespace JointTopology.HPages
noncomputable section
universe u

/-- Both adjacent indices are explicit to avoid transport in composites. -/
structure FilteredChain where
  C : ℤ → Type u
  [group : ∀ n, AddCommGroup (C n)]
  d : ∀ n m : ℤ, m = n - 1 → C n →+ C m
  dd : ∀ n m k h j (x : C n), d m k j (d n m h x) = 0
  F : ℤ → ∀ n, AddSubgroup (C n)
  mono : ∀ {p q : ℤ}, p ≤ q → ∀ n, F p n ≤ F q n
  preserves : ∀ p n m h, F p n ≤ (F p m).comap (d n m h)
  lo : ℤ
  hi : ℤ
  below : ∀ p, p < lo → ∀ n, F p n = ⊥
  above : ∀ p, hi ≤ p → ∀ n, F p n = ⊤

attribute [instance] FilteredChain.group

structure FilteredCochain where
  C : ℤ → Type u
  [group : ∀ n, AddCommGroup (C n)]
  d : ∀ n m : ℤ, m = n + 1 → C n →+ C m
  dd : ∀ n m k h j (x : C n), d m k j (d n m h x) = 0
  F : ℤ → ∀ n, AddSubgroup (C n)
  anti : ∀ {p q : ℤ}, p ≤ q → ∀ n, F q n ≤ F p n
  preserves : ∀ p n m h, F p n ≤ (F p m).comap (d n m h)
  lo : ℤ
  hi : ℤ
  below : ∀ p, p ≤ lo → ∀ n, F p n = ⊤
  above : ∀ p, hi < p → ∀ n, F p n = ⊥

attribute [instance] FilteredCochain.group

def FilteredCochain.reverse (A : FilteredCochain.{u}) : FilteredChain.{u} where
  C n := A.C (-n)
  d n m _ := A.d (-n) (-m) (by omega)
  dd _ _ _ _ _ x := A.dd _ _ _ _ _ x
  F p n := A.F (-p) (-n)
  mono h n := A.anti (Int.neg_le_neg h) (-n)
  preserves p n m _ := A.preserves (-p) (-n) (-m) (by omega)
  lo := -A.hi
  hi := -A.lo
  below p h n := A.above (-p) (by omega) (-n)
  above p h n := A.below (-p) (by omega) (-n)

namespace FilteredChain
variable (A : FilteredChain.{u})

def Z (r p n : ℤ) : AddSubgroup (A.C n) :=
  A.F p n ⊓ (A.F (p-r) (n-1)).comap (A.d n (n-1) rfl)

def denom (r p n : ℤ) : AddSubgroup (A.C n) :=
  A.Z (r-1) (p-1) n ⊔
    (A.Z (r-1) (p+r-1) (n+1)).map (A.d (n+1) n (by omega))

def rel (r p n : ℤ) : AddSubgroup (A.Z r p n) :=
  (A.denom r p n).comap (A.Z r p n).subtype

/-- Use total degree n, so the second page coordinate is n-p. Only r ≥ 1
is used for pages. -/
abbrev E (r p n : ℤ) := A.Z r p n ⧸ A.rel r p n

def cycleD (r p n s m : ℤ) (hs : s = p-r) (hm : m = n-1) :
    A.Z r p n →+ A.Z r s m :=
  ((A.d n m hm).comp (A.Z r p n).subtype).codRestrict _ fun x => by
    subst s m
    refine ⟨x.property.2, ?_⟩
    change A.d _ _ rfl (A.d n (n-1) rfl x.val) ∈ A.F _ _
    rw [A.dd]
    exact AddSubgroup.zero_mem _

def differential (r p n s m : ℤ) (hs : s = p-r) (hm : m = n-1) :
    A.E r p n →+ A.E r s m :=
  QuotientAddGroup.map _ _ (A.cycleD r p n s m hs hm) (by
    intro x hx
    change x.val ∈ A.denom r p n at hx
    change A.d n m hm x.val ∈ A.denom r s m
    obtain ⟨y, hy, z, hz, eq⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨w, _, rfl⟩ := hz
    rw [← eq, map_add, A.dd, add_zero]
    apply AddSubgroup.mem_sup_right
    have e : m+1 = n := by omega
    subst n
    exact ⟨y, by rw [show s+r-1 = p-1 by omega]; exact hy, rfl⟩)

abbrev pageHomology (r p n : ℤ) :=
  let out := A.differential r p n (p-r) (n-1) rfl rfl
  let inc := A.differential r (p+r) (n+1) p n (by omega) (by omega)
  out.ker ⧸ inc.range.comap out.ker.subtype

abbrev cycles (n : ℤ) := (A.d n (n-1) rfl).ker
abbrev boundaries (n : ℤ) :=
  (A.d (n+1) n (by omega)).range.comap (A.cycles n).subtype
abbrev homology (n : ℤ) := A.cycles n ⧸ A.boundaries n

/-- Classes represented by cycles in the filtered subcomplex. -/
def imageFiltration (p n : ℤ) : AddSubgroup (A.homology n) :=
  ((A.F p n).comap (A.cycles n).subtype).map (QuotientAddGroup.mk' (A.boundaries n))

abbrev graded (p n : ℤ) :=
  A.imageFiltration p n ⧸ (A.imageFiltration (p-1) n).comap (A.imageFiltration p n).subtype

def Converges : Prop :=
  ∀ p n : ℤ, ∃ R : ℤ, ∀ r : ℤ, R ≤ r → 1 ≤ r →
    Nonempty (A.E r p n ≃+ A.graded p n)

end FilteredChain

abbrev FilteredCochain.E (A : FilteredCochain.{u}) (r p n : ℤ) :=
  A.reverse.E r (-p) (-n)

def FilteredCochain.differential (A : FilteredCochain.{u}) (r p n : ℤ) :
    A.E r p n →+ A.E r (p+r) (n+1) :=
  A.reverse.differential r (-p) (-n) (-(p+r)) (-(n+1)) (by omega) (by omega)

namespace Expected

def denominatorContained : Prop :=
  ∀ (A : FilteredChain.{u}) (r p n : ℤ), 1 ≤ r → A.denom r p n ≤ A.Z r p n

def cycleType := ∀ (A : FilteredChain.{u}) (_r _p n : ℤ), AddSubgroup (A.C n)
def pageType := FilteredChain.{u} → ℤ → ℤ → ℤ → Type u
def differentialType := ∀ (A : FilteredChain.{u}) (r p n s m : ℤ),
  s = p-r → m = n-1 → (A.E r p n →+ A.E r s m)
def gradedType := FilteredChain.{u} → ℤ → ℤ → Type u
def convergenceType := FilteredChain.{u} → Prop
def reverseType := FilteredCochain.{u} → FilteredChain.{u}
def coDifferentialType := ∀ (A : FilteredCochain.{u}) (r p n : ℤ),
  A.E r p n →+ A.E r (p+r) (n+1)

end Expected
end
end JointTopology.HPages
