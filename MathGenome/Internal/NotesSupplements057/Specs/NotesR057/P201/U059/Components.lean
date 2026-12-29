import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects

open P201
open scoped InnerProductSpace
namespace Specs.NotesR057.P201.U059

def reH_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Hℂ Ω), ∀ᵐ x ∂domainMeasure Ω, reH Ω u x = (u x).re

def J_re : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), Jℝ Ω (reV Ω u) = reH Ω (Jℂ Ω u)

def reV_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), ∀ᵐ x ∂domainMeasure Ω, Jℝ Ω (reV Ω u) x = (Jℂ Ω u x).re

def reV_first_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (reV Ω u).val j x = (hFirstDerivative u.val j x).re

def imH_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Hℂ Ω), ∀ᵐ x ∂domainMeasure Ω, imH Ω u x = (u x).im

def J_im : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), Jℝ Ω (imV Ω u) = imH Ω (Jℂ Ω u)

def imV_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), ∀ᵐ x ∂domainMeasure Ω, Jℝ Ω (imV Ω u) x = (Jℂ Ω u x).im

def imV_first_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℂ Ω), ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (imV Ω u).val j x = (hFirstDerivative u.val j x).im

def ofRealH_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Hℝ Ω), ∀ᵐ x ∂domainMeasure Ω, ofRealH Ω u x = (u x : ℂ)

def J_ofReal : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℝ Ω), Jℂ Ω (ofRealV Ω u) = ofRealH Ω (Jℝ Ω u)

def ofRealV_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℝ Ω), ∀ᵐ x ∂domainMeasure Ω, Jℂ Ω (ofRealV Ω u) x = (Jℝ Ω u x : ℂ)

def ofRealV_first_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℝ Ω), ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (ofRealV Ω u).val j x = (hFirstDerivative u.val j x : ℂ)

def pairH_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Hℝ Ω), ∀ᵐ x ∂domainMeasure Ω, pairH Ω u v x = (u x : ℂ) + Complex.I * (v x : ℂ)

def J_pair : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Vℝ Ω), Jℂ Ω (pairV Ω u v) = pairH Ω (Jℝ Ω u) (Jℝ Ω v)

def pairV_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Vℝ Ω), ∀ᵐ x ∂domainMeasure Ω, Jℂ Ω (pairV Ω u v) x = (Jℝ Ω u x : ℂ) + Complex.I * (Jℝ Ω v x : ℂ)

def pairV_first_ae : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Vℝ Ω), ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (pairV Ω u v).val j x = (hFirstDerivative u.val j x : ℂ) + Complex.I * (hFirstDerivative v.val j x : ℂ)

def reH_pair : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Hℝ Ω), reH Ω (pairH Ω u v) = u

def imH_pair : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Hℝ Ω), imH Ω (pairH Ω u v) = v

def reconstructH : Prop := ∀ {n : ℕ} (Ω : Domain n) (z : Hℂ Ω), z = pairH Ω (reH Ω z) (imH Ω z)

def norm_sq_H : Prop := ∀ {n : ℕ} (Ω : Domain n) (z : Hℂ Ω), ‖z‖ ^ 2 = ‖reH Ω z‖ ^ 2 + ‖imH Ω z‖ ^ 2

def norm_ofRealH : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Hℝ Ω), ‖ofRealH Ω u‖ = ‖u‖

def reV_pair : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Vℝ Ω), reV Ω (pairV Ω u v) = u

def imV_pair : Prop := ∀ {n : ℕ} (Ω : Domain n) (u v : Vℝ Ω), imV Ω (pairV Ω u v) = v

def reconstructV : Prop := ∀ {n : ℕ} (Ω : Domain n) (z : Vℂ Ω), z = pairV Ω (reV Ω z) (imV Ω z)

def norm_sq_V : Prop := ∀ {n : ℕ} (Ω : Domain n) (z : Vℂ Ω), ‖z‖ ^ 2 = ‖reV Ω z‖ ^ 2 + ‖imV Ω z‖ ^ 2

def norm_ofRealV : Prop := ∀ {n : ℕ} (Ω : Domain n) (u : Vℝ Ω), ‖ofRealV Ω u‖ = ‖u‖

def paperInnerC_split : Prop := ∀ {n : ℕ} (Ω : Domain n) (z w : Hℂ Ω), paperInnerC Ω z w =
    ((⟪reH Ω z, reH Ω w⟫_ℝ + ⟪imH Ω z, imH Ω w⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪imH Ω z, reH Ω w⟫_ℝ - ⟪reH Ω z, imH Ω w⟫_ℝ : ℝ) : ℂ)

end Specs.NotesR057.P201.U059
