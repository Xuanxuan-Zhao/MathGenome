import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorSymbols
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MicroIdeal

noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.CommutatorSquare
open CommutatorSymbols RealPrincipal.Geometry ProperCalculus Adjoint
variable {n : ℕ} {U : Opens (E n)}

def Leading (m : ℝ) (K : Kernel U) (a : Sym n) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens (E n)) (b : Sym n), x ∈ V ∧ HasLocalLeftSymbol V m K b ∧
    a ∈ LeadingSymbol V m b

def Input (Q Qstar : Kernel U) (q c : Phase n → ℝ) (μ : E n → ℝ) : Prop :=
  Density U μ ∧ IsProperPsi 1 Q ∧ StarKernel μ Q Qstar ∧
  RealHomogeneousOn (puncturedChart U) 1 q ∧
  (∃ χ, SymbolCutoff χ ∧ Leading 1 Q (fun z => χ z.2 * q z)) ∧
  IsSymbol U 0 (fun z => (c z : ℂ)) ∧
  Leading 0 ((-Complex.I) • (Qstar - Q)) (fun z => c z)

def Bounds (m g : ℝ) (p : ℝ → Sym n) : Prop :=
  (∀ ε ∈ Icc (0:ℝ) 1, UniformSymbol univ m (p ε)) ∧
  (∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
    ‖mixed α β (p ε) z‖ ≤ C * rho z.2 ^ (m - (∑ i, β i : ℕ))) ∧
  ∀ ε ∈ Ioc (0:ℝ) 1, UniformSymbol univ (m-g) (p ε)

def UniformSmooth (T : ℝ → Kernel U) : Prop :=
  ∃ k : ℝ → Phase n → ℂ,
    (∀ ε ∈ Icc (0:ℝ) 1, ContDiffOn ℝ ∞ (k ε) (kernelDomain U : Set _) ∧
      ∀ φ : KernelTest U, T ε φ = kernelPairing (k ε) φ) ∧
    ∀ C ⊆ (kernelDomain U : Set _), IsCompact C → ∀ j : ℕ,
      ∃ M : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ C, ‖iteratedFDeriv ℝ j (k ε) z‖ ≤ M

def Localized (G : Set (Phase n)) (T : ℝ → Kernel U) : Prop :=
  (∃ C ⊆ (U : Set _), IsCompact C ∧ ∀ ε ∈ Icc (0:ℝ) 1,
    kernelSupport (T ε) ⊆ C ×ˢ C ∧ kernelMicrosupport (T ε) ⊆ G) ∧
  ∀ (P : Kernel U) (l : ℝ), IsProperPsi l P → Disjoint (kernelMicrosupport P) G →
    ∃ L R : ℝ → Kernel U, UniformSmooth L ∧ UniformSmooth R ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProductKernel P (T ε) (L ε) ∧ ProductKernel (T ε) P (R ε)

def Order (m g : ℝ) (G : Set (Phase n)) (T : ℝ → Kernel U) (p : ℝ → Sym n) : Prop :=
  Bounds m g p ∧ Localized G T ∧
  (∀ ε ∈ Ioc (0:ℝ) 1, IsProperPsi (m-g) (T ε)) ∧
  ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi m (T ε) ∧
    IsAmplitudeKernel (fun z => p ε (z.1,z.2.2)) (T ε)

def Quantizes (m g : ℝ) (G : Set (Phase n)) (T : ℝ → Kernel U)
    (a : ℝ → Phase n → ℝ) : Prop :=
  ∃ p, Order m g G T p ∧ Bounds (m-1) g (fun ε z => p ε z - a ε z)

def Identities (μ : E n → ℝ) (Q Qstar A B D Err R S : Kernel U) : Prop :=
  StarKernel μ A A ∧ ∃ Bs Ds X Y Z H : Kernel U,
    StarKernel μ B Bs ∧ StarKernel μ D Ds ∧
    ProductKernel Qstar A X ∧ ProductKernel A Q Y ∧ ProductKernel Bs B Z ∧
    ProductKernel Ds B H ∧ (-Complex.I) • (X - Y) = Z + Err + R ∧ A = H + S

def Symbols (q c : Phase n → ℝ) (W : Set (Phase n)) (V I : Set (Box n))
    (F : Phase n → Box n) (u v : ℝ) (y : Trans n) (s : ℝ) (N : ℕ)
    (k : Cuts n) (L : ℝ) (a b d e : ℝ → Phase n → ℝ) : Prop :=
    Good k V I u v y ∧ 0 < L ∧ Family (2*s) (2*N) a ∧ Family s N b ∧
    Family s N d ∧ Family (2*s) (2*N) e ∧
    (∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
      (z ∉ W → a ε z = 0 ∧ b ε z = 0 ∧ d ε z = 0 ∧ e ε z = 0) ∧
      (z ∈ W →
        let t := (F z).1
        let r := radial z
        let w := k.high r * r^s * regularizer N ε r * Real.exp (-L*t/2) *
          k.side (F z).2 * k.dec t
        let H := coefficient s L N ε r (c z) (hamiltonAction q radial z / r) k.dec t
        ((F z ∈ Icc k.left k.right ×ˢ tsupport k.side ∧ 1 ≤ r) → 1 ≤ H) ∧
        a ε z = (w * k.inc t)^2 ∧ b ε z = w * k.inc t * Real.sqrt H ∧
        d ε z = w * k.inc t / Real.sqrt H ∧
        e ε z = -2 * w^2 * k.inc t * deriv k.inc t ∧
        (2 ≤ r → -hamiltonAction q (a ε) z + c z * a ε z = b ε z ^ 2 + e ε z)) ∧
      a ε z = d ε z * b ε z) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ W, F z ∈ Ioo k.stop k.start ×ˢ k.small →
      2 ≤ radial z → δ * rho z.2 ^ s ≤ |b 0 z|

def Result (μ : E n → ℝ) (Q Qstar : Kernel U) (W : Set (Phase n))
    (F : Phase n → Box n) (s : ℝ) (N : ℕ) (k : Cuts n)
    (a b d e : ℝ → Phase n → ℝ) : Prop :=
  let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
  let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
  ∃ A B D Err R S : ℝ → Kernel U,
    Quantizes (2*s) (2*N) G A a ∧ Quantizes s N G B b ∧ Quantizes s N G D d ∧
    Quantizes (2*s) (2*N) J Err e ∧
    (∃ p, Order (2*s-1) (2*N) G R p) ∧ (∃ p, Order (2*s-1) (2*N) G S p) ∧
    (∃ h : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
      IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * h z.2.1) (B ε)) ∧
    ∀ ε ∈ Icc (0:ℝ) 1, Identities μ Q Qstar (A ε) (B ε) (D ε) (Err ε) (R ε) (S ε)

def Expected.construct : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {Q Qstar : Kernel U} {μ : E n → ℝ}
    {q c : Phase n → ℝ} {W : Set (Phase n)}
    {V I : Set (Box n)} {F : Phase n → Box n} {u v : ℝ} {y : Trans n},
    Input Q Qstar q c μ → HamiltonFlowBox U q W V F →
    u ≤ v → (∀ t ∈ Icc u v, (t,y) ∈ V) → IsOpen I → (u,y) ∈ I →
    ∀ (s : ℝ) (N : ℕ), ∃ (k : Cuts n) (L : ℝ) (a b d e : ℝ → Phase n → ℝ),
    Symbols q c W V I F u v y s N k L a b d e ∧ Result μ Q Qstar W F s N k a b d e

end JointExpansions.AN19.CommutatorSquare
