import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series
import Mathlib.Data.Finsupp.Weight

noncomputable section
open MvPowerSeries FourVolumes.EQ01.Series.Spec
open scoped Classical
namespace FourVolumes.EQ01.MixedReduction.Spec
variable {d N : ℕ} {q : Fin N → ℕ}
abbrev A (d : ℕ) := Fin d →₀ ℕ
abbrev SeriesOver (K : Type) (d : ℕ) := Scalar (Option (Fin d)) K
abbrev Lower (d : ℕ) {N : ℕ} (q : Fin N → ℕ) :=
  Σ j : Fin N, Σ l : Fin (q j), {a : A d // a.degree + l.val < q j}
abbrev FamilyOver (K : Type) (d : ℕ) {N : ℕ} (q : Fin N → ℕ) := Lower d q → SeriesOver K d

abbrev B := SeriesOver ℝ
abbrev Family (d : ℕ) {N : ℕ} (q : Fin N → ℕ) := FamilyOver ℝ d q

variable {K : Type} [RCLike K]

def spatial (a : A d) (v : SeriesOver K d) : SeriesOver K d :=
  a.toMultiset.toList.foldr (fun i => diff (some i)) v

def prolong (q : Fin N → ℕ) (u : Fin N → SeriesOver K d) : FamilyOver K d q :=
  fun r => spatial r.2.2.val ((diff none)^[r.2.1.val] (u r.1))

def base (hq : ∀ j, 0 < q j) (v : FamilyOver K d q) (j : Fin N) : SeriesOver K d :=
  v ⟨j, ⟨0,hq j⟩, 0, by simp [hq]⟩

lemma splitIndex (a : A d) (ha : a ≠ 0) :
    ∃ i b, a = b + Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
  exact ⟨i, _, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))).symm⟩

/-- Read a jet directly or via one spatial derivative at the upper boundary. -/
def readJet (v : FamilyOver K d q) (j : Fin N) (l : Fin (q j)) (a : A d)
    (h : a.degree + l.val ≤ q j) : SeriesOver K d :=
  if e : a.degree + l.val < q j then v ⟨j,l,a,e⟩ else
    let s := splitIndex a (by intro ha; subst a; simp at e)
    let i := s.choose
    let b := s.choose_spec.choose
    diff (some i) (v ⟨j,l,b,by
      have hb : a = b + Finsupp.single i 1 := s.choose_spec.choose_spec
      rw [hb, map_add, Finsupp.degree_single] at h
      omega⟩)

def alpha (r : MixedJet d q) : A d :=
  Finsupp.equivFunOnFinite.symm (fun h => (r.2.val.2 h).val)

def jets (v : FamilyOver K d q) (r : MixedJet d q) : SeriesOver K d :=
  readJet v r.1 r.2.val.1 (alpha r) (by rw [Finsupp.degree_eq_sum]; exact r.2.property)

def data (g : MixedData d q K) (r : Lower d q) :=
  mixedPartial r.2.2.val (g r.1 r.2.1)

variable (x : Fin d → K) (F : MixedRhs d q K) (g : MixedData d q K)

def rhs (v : FamilyOver K d q) (r : Lower d q) : SeriesOver K d :=
  if h : r.2.1.val + 1 < q r.1 then
    readJet v r.1 ⟨_,h⟩ r.2.2.val (by have := r.2.2.property; dsimp; omega)
  else formalRhs (fun y => F y r.1) x (mixedInitial q g x) (jets v)

def Reduced (v : FamilyOver K d q) : Prop :=
  (∀ r, slice 0 (v r) = taylor x (data g r)) ∧
  (∀ r, constantCoeff (jets v r) = mixedInitial q g x r) ∧
  ∀ r, diff none (v r) = rhs x F g v r

def reductionType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → ℝ) (F : MixedRhs d q ℝ)
    (g : MixedData d q ℝ) (h : MixedAnalytic q x F g),
    (∃! u, MixedFormal q x F g u) ∧
    (∃! v, Reduced x F g v) ∧
    (∀ u, MixedFormal q x F g u → Reduced x F g (prolong q u)) ∧
    ∀ v, Reduced x F g v → MixedFormal q x F g (base h.1 v) ∧
      v = prolong q (base h.1 v) ∧
      ∀ r, jets v r = mixedDiff (jetIndex r) (base h.1 v r.1)

def complexReductionType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → ℂ) (F : MixedRhs d q ℂ)
    (g : MixedData d q ℂ) (h : MixedAnalytic q x F g),
    (∃! u, MixedFormal q x F g u) ∧
    (∃! v, Reduced x F g v) ∧
    (∀ u, MixedFormal q x F g u → Reduced x F g (prolong q u)) ∧
    ∀ v, Reduced x F g v → MixedFormal q x F g (base h.1 v) ∧
      v = prolong q (base h.1 v) ∧
      ∀ r, jets v r = mixedDiff (jetIndex r) (base h.1 v r.1)

end FourVolumes.EQ01.MixedReduction.Spec
