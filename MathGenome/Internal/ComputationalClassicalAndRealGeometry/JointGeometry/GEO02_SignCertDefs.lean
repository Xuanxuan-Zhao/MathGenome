import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignCertDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones

/-! Shared certificate definitions and their connection to the generated preordering. -/

namespace JointGeometry.GEO02

noncomputable section

open scoped BigOperators

abbrev SignSystem (K : Type*) [CommSemiring K] (n ng nh nu nf : ℕ) :=
  Specs.JointGeometry.GEO02.SignSystem K n ng nh nu nf

abbrev SignCertificateData (L : Type*) [CommSemiring L] (n ng nh nu nf : ℕ) :=
  Specs.JointGeometry.GEO02.SignCertificateData L n ng nh nu nf

variable {K L : Type*}

abbrev SignSystem.map [CommRing K] [CommRing L] {n ng nh nu nf : ℕ} (φ : K →+* L)
    (S : SignSystem K n ng nh nu nf) : SignSystem L n ng nh nu nf :=
  Specs.JointGeometry.GEO02.SignSystem.map φ S

abbrev SignSystem.IsSolution [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L] {n ng nh nu nf : ℕ}
    (S : SignSystem K n ng nh nu nf) (φ : K →+* L) (x : Fin n → L) : Prop :=
  Specs.JointGeometry.GEO02.SignSystem.IsSolution S φ x

abbrev SignSystem.Feasible [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L] {n ng nh nu nf : ℕ}
    (S : SignSystem K n ng nh nu nf) (φ : K →+* L) : Prop :=
  Specs.JointGeometry.GEO02.SignSystem.Feasible S φ

abbrev SignSystem.preorderingGenerators [CommSemiring K] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf) :
    Fin (ng + nh) → MvPolynomial (Fin n) K :=
  Specs.JointGeometry.GEO02.SignSystem.preorderingGenerators S

abbrev SignSystem.squarefreeProduct [CommRing K] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf)
    (s : Finset (Fin (ng + nh))) : MvPolynomial (Fin n) K :=
  Specs.JointGeometry.GEO02.SignSystem.squarefreeProduct S s

abbrev SignCertificateData.monoidProduct [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) : MvPolynomial (Fin n) L :=
  Specs.JointGeometry.GEO02.SignCertificateData.monoidProduct c S

abbrev SignCertificateData.preorderingTerm [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) : MvPolynomial (Fin n) L :=
  Specs.JointGeometry.GEO02.SignCertificateData.preorderingTerm c S

abbrev SignCertificateData.equalitySummand [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) (l : Fin nf) : MvPolynomial (Fin n) L :=
  Specs.JointGeometry.GEO02.SignCertificateData.equalitySummand c S l

abbrev SignCertificateData.IsCertificate [CommRing K] [CommRing L] {n ng nh nu nf : ℕ}
    (c : SignCertificateData L n ng nh nu nf) (S : SignSystem K n ng nh nu nf)
    (φ : K →+* L) : Prop :=
  Specs.JointGeometry.GEO02.SignCertificateData.IsCertificate c S φ

abbrev SignCertificateData.TermDegreesLE [CommRing K] [CommRing L] {n ng nh nu nf : ℕ}
    (c : SignCertificateData L n ng nh nu nf) (S : SignSystem K n ng nh nu nf)
    (φ : K →+* L) (B : ℕ) : Prop :=
  Specs.JointGeometry.GEO02.SignCertificateData.TermDegreesLE c S φ B

abbrev SignCertificate [CommRing K] [CommRing L] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf) (φ : K →+* L) :=
  Specs.JointGeometry.GEO02.SignCertificate S φ

theorem SignCertificateData.preorderingTerm_mem_generatedPreordering
    [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf) (S : SignSystem L n ng nh nu nf) :
    c.preorderingTerm S ∈ GEO13.generatedPreordering S.preorderingGenerators :=
  ⟨fun s => ∑ t : Fin (c.squareCount s), c.square s t ^ 2,
    fun s => ⟨c.squareCount s, c.square s, rfl⟩, rfl⟩

end

end JointGeometry.GEO02
