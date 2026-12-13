import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer

noncomputable section
open CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPointLocalKoszul
open AnalyticD Spencer.Hol
open Classical
set_option backward.isDefEq.respectTransparency false

variable {T : TopCat.{0}} {n q : ℕ} {U V : Opens T}

/-- Definitionally Spencer.omitIndex, which is in the Spencer implementation. -/
def delete (I : Index n (q+1)) (j : Fin (q+1)) : Index n q where
  toFun k := I (j.succAbove k)
  inj' := I.injective.comp (Fin.strictMono_succAbove j).injective
  map_rel_iff' := by
    intro u v
    exact I.map_rel_iff.trans (Fin.strictMono_succAbove j).le_iff_le

variable (H : Functions T)
abbrev Term (n : ℕ) (U : Opens T) (q : ℕ) := Index n q → Sec H.F U

def centered (x : Fin n → Sec H.F U) (p : U) (i : Fin n) :=
  x i - H.ev U (x i) p • H.one U

def chainBoundary (y : Fin n → Sec H.F U) (s : Term H n U (q+1)) : Term H n U q :=
  ∑ I : Index n (q+1), ∑ j : Fin (q+1),
    (-1 : ℤ)^j.val • Pi.single (delete I j) (H.mul (y (I j)) (s I))

def cochainBoundary (y : Fin n → Sec H.F U) (s : Term H n U q) : Term H n U (q+1) :=
  fun I => ∑ j, (-1 : ℤ)^j.val • H.mul (y (I j)) (s (delete I j))

def cut (h : V ≤ U) {ι : Type} (s : ι → Sec H.F U) := fun i => restrict H.F h (s i)

def Coboundary (y : Fin n → Sec H.F U) : ∀ q, Term H n U q → Prop
  | 0, s => s = 0
  | q+1, s => ∃ t : Term H n U q, cochainBoundary H y t = s

def ExactChart (p : U) (y : Fin n → Sec H.F U) : Prop :=
  ∀ (V : Opens T) (h : V ≤ U), let b := cut H h y
  (∀ q (s : Term H n V (q+2)), chainBoundary H b (chainBoundary H b s) = 0) ∧
  (∀ q (s : Term H n V q), cochainBoundary H b (cochainBoundary H b s) = 0) ∧
  (∀ q (s : Term H n V (q+1)), chainBoundary H b s = 0 →
    ∀ z : V, ∃ W : Opens T, ∃ k : W ≤ V, z.val ∈ W ∧
      ∃ t : Term H n W (q+2), chainBoundary H (cut H k b) t = cut H k s) ∧
  (∀ s : Term H n V 0, ∀ z : V,
    (z.val = p.val → ∀ I, H.ev V (s I) z = 0) ↔
      ∃ W : Opens T, ∃ k : W ≤ V, z.val ∈ W ∧
        ∃ t : Term H n W 1, chainBoundary H (cut H k b) t = cut H k s) ∧
  (∀ q (s : Term H n V q), cochainBoundary H b s = 0 →
    ∀ z : V, (z.val = p.val → q = n → ∀ I, H.ev V (s I) z = 0) ↔
      ∃ W : Opens T, ∃ k : W ≤ V, z.val ∈ W ∧
        Coboundary H (cut H k b) q (cut H k s)) ∧
  (∀ z : V, ∀ c : ℂ, ∃ f : Sec H.F V, H.ev V f z = c)

def Contractible (y : Fin n → Sec H.F U) : Prop :=
  ∃ a : ∀ q, Term H n U q →ₗ[ℂ] Term H n U (q+1),
  ∃ b : ∀ q, Term H n U (q+1) →ₗ[ℂ] Term H n U q,
    (∀ s, chainBoundary H y (a 0 s) = s) ∧
    (∀ q s, chainBoundary H y (a (q+1) s) + a q (chainBoundary H y s) = s) ∧
    (∀ s, b 0 (cochainBoundary H y s) = s) ∧
    (∀ q s, b (q+1) (cochainBoundary H y s) + cochainBoundary H y (b q s) = s)

def LocalCalculation : Prop :=
  ∀ {T : TopCat.{0}} (H : Functions T) {n : ℕ}
    (e : OpenPartialHomeomorph T (Fin n → ℂ)),
    (∀ (V : Opens T), (V : Set T) ⊆ e.source → ∀ f : (Fin n → ℂ) → ℂ,
      (∃ s : Sec H.F V, ∀ z : V, H.ev V s z = f (e z.val)) ↔ ∀ z : V, AnalyticAt ℂ f (e z.val)) →
    let U : Opens T := ⟨e.source,e.open_source⟩
    ∀ (x : Fin n → Sec H.F U), (∀ i (z : U), H.ev U (x i) z = e z.val i) →
    ∀ p : U, let y := centered H x p
    ExactChart H p y ∧ ∀ z : U, z ≠ p →
      ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
        ∀ V : Opens T, ∀ h : V ≤ W, Contractible H (cut H (h.trans k) y)

end GeoVolumeTwo.DopPointLocalKoszul
