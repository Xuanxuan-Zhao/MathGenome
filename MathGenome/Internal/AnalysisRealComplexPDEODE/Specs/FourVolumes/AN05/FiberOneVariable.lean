import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DivisionModuloIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberFactors

noncomputable section
open Filter Topology Polynomial
open scoped Classical
namespace FourVolumes.AN05.FiberOneVariable
variable {n m : ℕ} {V : Set (Cn n)}

def point (b : Cn n) (a : ℂ) : Cn (n+1) := Fin.snoc b a

def pull (b : Cn n) (a : ℂ) : germRing b →+* germRing (point b a) :=
  (translateGerm 0 (point b a)).comp ((adjoinLast n).comp (translateGerm b 0))

def coord (b : Cn n) (a : ℂ) : germRing (point b a) :=
  translateGerm 0 (point b a)
    (coordinateGerm (Fin.last n) + FiberFactors.constantGerm (n+1) a)

structure Data (V : Set (Cn n)) (b : Cn n) (W : Cn n → ℂ[X]) (m : ℕ) : Prop where
  op : IsOpen V
  mem : b ∈ V
  pos : 0 < m
  deg : ∀ x ∈ V, (W x).Monic ∧ (W x).natDegree = m
  holo : ∀ j, HolomorphicOn (fun x => (W x).coeff j) V

variable {b : Cn n} {W : Cn n → ℂ[X]} (h : Data V b W m)

def coefficient (h : Data V b W m) (j : ℕ) : germRing b :=
  ⟨_, fun x => (W x).coeff j, ⟨V,h.op,h.mem,h.holo j⟩,rfl⟩

def equation (h : Data V b W m) (a : ℂ) : germRing (point b a) :=
  ∑ j ∈ Finset.range (m+1), pull b a (coefficient h j) * coord b a ^ j

def idealAt (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ) :=
  Ideal.span {equation h a} ⊔ J.map (pull b a)

abbrev Q (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ) :=
  ↥(germRing (point b a)) ⧸ idealAt h J a

def scalar (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ) :
    (↥(germRing b) ⧸ J) →+* Q h J a :=
  Ideal.Quotient.lift J ((Ideal.Quotient.mk (idealAt h J a)).comp (pull b a))
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J.map (pull b a) ≤ idealAt h J a from le_sup_right) (Ideal.mem_map_of_mem _ hx))

def evaluate (h : Data V b W m) (J : Ideal ↥(germRing b))
    (c : Fin m → (↥(germRing b) ⧸ J)) (a : (W b).roots.toFinset) : Q h J a.val :=
  ∑ i, scalar h J a.val (c i) * Ideal.Quotient.mk _ (coord b a.val) ^ i.val

def representatives : Prop :=
  ∀ {n : ℕ} (b : Cn n) (a : ℂ),
    (∀ (g : germRing b) (f : Cn n → ℂ), g.val = (f : Germ (𝓝 b) ℂ) →
      (pull b a g).val = (fun z : Cn (n+1) => f (Fin.init z) : Germ (𝓝 (point b a)) ℂ)) ∧
    (coord b a).val = (fun z : Cn (n+1) => z (Fin.last n) : Germ (𝓝 (point b a)) ℂ) ∧
    ∀ {m V} {W : Cn n → ℂ[X]} (h : Data V b W m),
      (equation h a).val = (fun z : Cn (n+1) =>
        (W (Fin.init z)).eval (z (Fin.last n)) : Germ (𝓝 (point b a)) ℂ)

def simultaneousDivision : Prop :=
  ∀ {n m : ℕ} {V : Set (Cn n)} {b : Cn n} {W : Cn n → ℂ[X]}
    (h : Data V b W m) (J : Ideal ↥(germRing b)), Function.Bijective (evaluate h J)

end FourVolumes.AN05.FiberOneVariable
