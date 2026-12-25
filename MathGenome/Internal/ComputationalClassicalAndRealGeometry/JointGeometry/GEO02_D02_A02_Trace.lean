import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Trace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Frobenius
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry

universe u

namespace JointGeometry.ShortWeierstrass.Frobenius

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.CurveDegree (compEndomorphism idEndomorphism)
open Specs.JointGeometry.ShortWeierstrass.Frobenius (TraceLaw geometric)
open private endomorphism_ext quadratic_zsmul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01

attribute [local instance] Classical.decEq

private theorem hasse_of_sq_le (t q : ℤ) (h : t ^ 2 ≤ 4 * q) :
    |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  have hreal : (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
  have hs : ((t : ℝ) / 2) ^ 2 ≤ (q : ℝ) := by nlinarith only [hreal]
  have ha := Real.abs_le_sqrt hs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  linarith only [ha]

private theorem mapComp {K : Type u} [Field K] {W : Data K}
    (a b : Endomorphism W) (L : Type u) [Field L] [Algebra K L] (P : Point W L) :
    (compEndomorphism a b).mapPoint L P = b.mapPoint L (a.mapPoint L P) := rfl

private theorem mapId {K : Type u} [Field K] (W : Data K)
    (L : Type u) [Field L] [Algebra K L] (P : Point W L) :
    (idEndomorphism W).mapPoint L P = P := rfl

theorem traceLaw : TraceLaw.{u} := by
  intro k _ _ hk E π hπ
  dsimp only
  let K := AlgebraicClosure k
  let W := geometric E
  let q : ℤ := Fintype.card k
  let t : ℤ := q + 1 - Nat.card (Point E k)
  have hK : 3 < ringChar K := by rwa [← Algebra.ringChar_eq k K]
  obtain ⟨hI, G, hzero, hadd, hsmul, hD0, hpos, hmul, hpar, ⟨B, hB, hsymm⟩, hscalar⟩ :=
    DegreeForm.degreeForm hK W
  let := hI
  let := G
  let D (a : Endomorphism W) : ℤ := degree a
  let e := idEndomorphism W
  let π₂ := compEndomorphism π π
  have hmapSub (a b : Endomorphism W) (L : Type u) [Field L] [Algebra K L]
      (P : Point W L) : (a - b).mapPoint L P = a.mapPoint L P - b.mapPoint L P := by
    rw [sub_eq_add_neg a b, hadd, ← neg_one_zsmul b, hsmul, neg_one_zsmul, sub_eq_add_neg]
  obtain ⟨f, hf, _, hDf⟩ := oneSubDegree hk π hπ
  have heq : e - π = f := by
    apply endomorphism_ext W
    intro L _ _ P
    rw [hmapSub, mapId, hf]
  have hDadd (a b : Endomorphism W) : D (a + b) = D a + D b + B a b := by
    have h : B a b = D (a + b) - D a - D b := hB a b
    omega
  have hDpar (a b : Endomorphism W) :
      D (a + b) + D (a - b) = 2 * D a + 2 * D b := by
    simpa only [D, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℤ)) (hpar a b)
  have hDsub (a b : Endomorphism W) : D (a - b) = D a + D b - B a b := by
    linarith only [hDadd a b, hDpar a b]
  have hDmul (a b : Endomorphism W) : D (compEndomorphism a b) = D a * D b := by
    simpa only [D, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ℤ)) (hmul a b)
  have hDzero : D 0 = 0 := by
    change (degree (0 : Endomorphism W) : ℤ) = 0
    exact_mod_cast hD0
  have hDzsmul (n : ℤ) (a : Endomorphism W) : D (n • a) = n ^ 2 * D a :=
    quadratic_zsmul D hDzero hDpar a n
  have hDe : D e = 1 := by simpa [D, e] using hscalar 1
  have hDπ : D π = q := by
    change (degree π : ℤ) = (Fintype.card k : ℤ)
    exact_mod_cast frobeniusDegree hk π hπ
  have hDsubπ : D (e - π) = (Nat.card (Point E k) : ℤ) := by
    rw [heq]
    change (degree f : ℤ) = (Nat.card (Point E k) : ℤ)
    exact_mod_cast hDf
  have htrace : B e π = t := by
    rw [hDsub, hDe, hDπ] at hDsubπ
    dsimp only [t]
    omega
  have hBzsmul (m n : ℤ) (a b : Endomorphism W) :
      B (m • a) (n • b) = m * n * B a b := by
    simp only [map_zsmul, AddMonoidHom.zsmul_apply, Int.zsmul_eq_mul]
    ring
  have hform (m n : ℤ) :
      D (m • e - n • π) = m ^ 2 - t * m * n + q * n ^ 2 := by
    rw [hDsub, hDzsmul, hDzsmul, hBzsmul, hDe, hDπ, htrace]
    ring
  have hhasse : |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
    apply hasse_of_sq_le
    have hnonneg : 0 ≤ D (t • e - (2 : ℤ) • π) := Int.natCast_nonneg _
    rw [hform] at hnonneg
    nlinarith only [hnonneg]
  have hDπ₂ : D π₂ = q ^ 2 := by
    rw [show π₂ = compEndomorphism π π from rfl, hDmul, hDπ, pow_two]
  have hcomp : compEndomorphism (e + π) π = π + π₂ := by
    apply endomorphism_ext W
    intro L _ _ P
    rw [mapComp, hadd, mapId, map_add, hadd, mapComp]
  have hcross : B π π₂ = q * t := by
    have h := hDmul (e + π) π
    rw [hcomp, hDadd π π₂, hDadd e π, hDπ₂, hDe, hDπ, htrace] at h
    linarith only [h]
  have hsquare : compEndomorphism (e + π) (e + π) = e + (2 : ℤ) • π + π₂ := by
    apply endomorphism_ext W
    intro L _ _ P
    rw [mapComp, hadd, mapId, hadd, mapId, map_add, hadd, hadd, mapId, hsmul, mapComp]
    abel
  have hsquareTrace : B e π₂ = t ^ 2 - 2 * q := by
    have h := hDmul (e + π) (e + π)
    rw [hsquare, hDadd (e + (2 : ℤ) • π) π₂, hDadd e ((2 : ℤ) • π),
      hDzsmul, hDπ₂, hDadd e π, hDe, hDπ, htrace] at h
    simp only [map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      Int.zsmul_eq_mul, hcross, show B e ((2 : ℤ) • π) = 2 * t by
        rw [map_zsmul, Int.zsmul_eq_mul, htrace]] at h
    linarith only [h]
  have hvanish : D (π₂ - t • π + q • e) = 0 := by
    rw [hDadd, hDsub, hDzsmul, hDzsmul, hDπ₂, hDπ, hDe]
    simp only [map_sub, AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      Int.zsmul_eq_mul]
    rw [hsymm π₂ π, hcross, hsymm π₂ e, hsquareTrace, hsymm π e, htrace]
    ring
  have hnat : degree (π₂ - t • π + q • e) = 0 := by
    change (degree (π₂ - t • π + q • e) : ℤ) = 0 at hvanish
    exact_mod_cast hvanish
  have hendo : π₂ - t • π + q • e = 0 := by
    by_contra hne
    have hp : 0 < degree (π₂ - t • π + q • e) := hpos _ hne
    rw [hnat] at hp
    exact (Nat.lt_irrefl 0) hp
  exact ⟨hI, G, hzero, hadd, hsmul, B, hB, htrace, hform, hhasse, hsquareTrace, hnat, hendo⟩

end JointGeometry.ShortWeierstrass.Frobenius
