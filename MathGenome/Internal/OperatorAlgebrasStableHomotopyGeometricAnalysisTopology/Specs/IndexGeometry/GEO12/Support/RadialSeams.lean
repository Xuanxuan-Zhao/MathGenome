import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize

noncomputable section
namespace IndexGeometry.GEO12.RadialSeams
open IndexGeometry.TOP05 Thom RelativeKSpec SymbolSpec
set_option maxHeartbeats 1200000
variable {M : Manifold}
def trivial (M : Manifold) (n : ℕ) : SmoothBundle M ℂ where
  rank := n
  fiber _ := Fin n → ℂ
  patch _ := Set.univ
  opened _ := isOpen_univ
  covers _ := Set.mem_univ _
  coord _ _ := LinearEquiv.refl ℂ _
  transition _ _ _ _ := contMDiffOn_const

variable {E : B M} (P : Summand E)
abbrev ambient := trivial M P.n

variable (C : SymbolSpec.Model M)
def square (x : M) (ξ : Cotangent M x) :=
  normSq C.V C.g (C.V.point x ((C.dual x).symm ξ))

lemma positive (x : M) (ξ : Cotangent M x) (h : ξ ≠ 0) : 0 < square C x ξ :=
  (C.g _).pos _ _ (fun e => h ((C.dual x).symm.injective (e.trans (map_zero _).symm)))

def direction (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) : S C := by
  let v := (C.dual x).symm ξ
  let r := (Real.sqrt (square C x ξ))⁻¹
  have eq : normSq C.V C.g (C.V.point x (r • v)) = 1 := by
    have hp := positive C x ξ hn
    have hs : r * (r * square C x ξ) = 1 := by
      unfold r
      rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
    unfold normSq
    dsimp [PlaneBundle.point]
    rw [(C.g _).smul, ← (C.g _).symm, (C.g _).smul]
    exact hs
  exact ⟨⟨_,eq.le⟩,eq⟩

variable {C} {F : B M} (Q : Summand F)
def inverse (u : Seam C E F) : Seam C F E :=
  ⟨fun p => (u.e p).symm,u.back,u.cont⟩
def slice (H : PathIso C E F) (t : unitInterval) : Seam C E F where
  e p := H.e (p,t)
  cont := by intro T _ x v hv; exact H.cont ((endpoint _ t).comp x) v hv
  back := by intro T _ x v hv; exact H.back ((endpoint _ t).comp x) v hv

open Classical in
def extend (u : Seam C E F) : Psi.Symbol (ambient P) (ambient Q) :=
  fun x ξ => if h : ξ ≠ 0 then
    (Q.i x).comp ((u.e (direction C x ξ h)).toLinearMap.comp (P.r x)) else 0

def Spec.seam : Prop := ∀ {M : Manifold}, Closed M → ∀ {C : SymbolSpec.Model M}
    {E F : B M} (P : Summand E) (Q : Summand F) (u : Seam C E F),
    SmoothSeam C P Q u → Psi.HomogeneousSymbol 0 (extend P Q u) ∧
      Psi.HomogeneousSymbol 0 (extend Q P (inverse u))

def Spec.path : Prop := ∀ {M : Manifold}, Closed M → ∀ {C : SymbolSpec.Model M}
    {E F : B M} (P : Summand E) (Q : Summand F) (J : PathIso C E F),
    SymbolSpec.SmoothPath C P Q J →
    ∃ σ : ℝ → Psi.Symbol (ambient P) (ambient Q), Psi.SmoothPath 0 σ ∧
      (∀ t : unitInterval, σ t = extend P Q (slice J t)) ∧
      ∀ t : unitInterval, Psi.HomogeneousSymbol 0 (extend Q P (inverse (slice J t)))
end IndexGeometry.GEO12.RadialSeams
