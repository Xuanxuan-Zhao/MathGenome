import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.JuliaExistSpec

open RatdefsSpec (Rat ratIterate)
open DynSpec
open Set

def fatouSet_open_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), IsOpen (fatouSet f)

def juliaSet_closed_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), IsClosed (juliaSet f)

/-- Complete invariance is expressed as equality with the full preimage. -/
def fatouSet_preimage_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), f.val ⁻¹' fatouSet f = fatouSet f

def juliaSet_preimage_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), f.val ⁻¹' juliaSet f = juliaSet f

/-- Every representative of a positive iterate has the same normality locus. -/
def fatouSet_iterate_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {m : ℕ}, 0 < m →
    ∀ g : Rat (d ^ m), g.val = ratIterate f m → fatouSet g = fatouSet f

def juliaSet_iterate_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {m : ℕ}, 0 < m →
    ∀ g : Rat (d ^ m), g.val = ratIterate f m → juliaSet g = juliaSet f

def juliaSet_nonempty_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → (juliaSet f).Nonempty

end YeChenII.JuliaExistSpec
