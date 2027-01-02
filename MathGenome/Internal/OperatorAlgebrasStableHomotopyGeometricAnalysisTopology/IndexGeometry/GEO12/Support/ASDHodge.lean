import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDHodge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.ASD
open Operators C01_04 C01_05 C02_02
open private harmonicZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
open private lapEll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
set_option maxHeartbeats 1500000

variable {M : Manifold} {E F : SmoothBundle M ℂ}

private lemma smoothDegree (hM : Closed M) {n : ℕ} (C : FirstOrderComplex M ℂ n)
    (ell : C.Elliptic) (A : C.Adjoints) (ν : Sobolev.DensityMeasure A.density) (i : Fin n) :
    FiniteDimensional ℂ (C.harmonic A i) ∧
    ∀ f : (C.B i).sections, ∃ z u v,
      block C.d i (nextDeg i) z = 0 ∧ C.adjointBlock A (prev i) i z = 0 ∧
      f = z + block C.d (prev i) i u + C.adjointBlock A i (nextDeg i) v := by
  let P : Parts C := fun j => (Sobolev.Scale.partition_exists hM (C.B j)).some
  let S (s : ℝ) : Scale C A P s := fun j =>
    (Sobolev.Scale.model_exists (d := A.density) hM (P j) s).some
  obtain ⟨_,_,_,fin,_⟩ := (C01_04.elliptic hM (lapEll hM ell A i) ν
    (A.metric i) (A.metric i) (P i) (P i)).2.2
  refine ⟨fin, fun f => ?_⟩
  obtain ⟨g,p,hp⟩ := C02_02.hodge hM C ell A ν P (S 1) (S 0)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ph,_,_,dec⟩ := (hp i).1
  have hz := harmonicZero hM ν P i _ (ph f)
  exact ⟨p i f, _, _, hz.1, hz.2, dec f⟩

private def pairBundles (E F : SmoothBundle M ℂ) (i : Fin 2) :=
  if i = 0 then E else F

private def pairComplex (D : DifferentialOperator E F 1) : FirstOrderComplex M ℂ 2 where
  B := pairBundles E F
  d := by
    intro i j h
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact D
  square := by
    intro j
    fin_cases j
    · change D.act.comp (0 : Module.End ℂ E.sections) = 0
      exact LinearMap.comp_zero _
    · change (0 : Module.End ℂ F.sections).comp D.act = 0
      exact LinearMap.zero_comp _

private lemma pairEll {D : DifferentialOperator E F 1} (ell : D.Elliptic) :
    (pairComplex D).Elliptic := by
  intro x ξ hξ j
  have he := ell x ξ hξ
  fin_cases j
  · change LinearMap.range (0 : Module.End ℂ (Fin E.rank → ℂ)) =
      LinearMap.ker (Matrix.toLin' (D.symbolMatrix x ξ))
    rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr he.1]
  · change LinearMap.range (Matrix.toLin' (D.symbolMatrix x ξ)) =
      LinearMap.ker (0 : Module.End ℂ (Fin F.rank → ℂ))
    rw [LinearMap.ker_zero, LinearMap.range_eq_top.mpr he.2]

private def pairAdj {ρ : PositiveDensity M} {h : E.Metric} {k : F.Metric}
    {D : DifferentialOperator E F 1} {T : DifferentialOperator F E 1}
    (adj : FormalAdjoint ρ h k D T) : (pairComplex D).Adjoints where
  density := ρ
  metric := by
    intro i
    by_cases hi : i = 0
    · subst i; exact h
    · have hi1 : i = 1 := by omega
      subst i; exact k
  starD := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact T
  adjoint := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact adj

private lemma realDegree {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y) (L : Y →ₗ[ℝ] X)
    (e : X × X ≃+ E.sections) (f : Y × Y ≃+ F.sections)
    (scale : ∀ (r : ℝ) x, e (r • x) = (r : ℂ) • e x)
    (d : E.sections →ₗ[ℂ] F.sections) (t : F.sections →ₗ[ℂ] E.sections)
    (hd : ∀ x : X × X, d (e x) = f (B x.1, B x.2))
    (ht : ∀ y : Y × Y, t (f y) = e (L y.1, L y.2))
    (H : Submodule ℂ E.sections) (fin : FiniteDimensional ℂ H)
    (inc : ∀ z, d z = 0 → z ∈ H)
    (split : ∀ w, ∃ z v, d z = 0 ∧ w = z + t v) :
    FiniteDimensional ℝ (LinearMap.ker B) ∧ LinearMap.ker B ⊔ LinearMap.range L = ⊤ := by
  constructor
  · let := Module.restrictScalars ℝ ℂ ↥H
    let := IsScalarTower.restrictScalars ℝ ℂ ↥H
    let j : X →ₗ[ℝ] X × X := LinearMap.inl ℝ X X
    have mem (x : LinearMap.ker B) : e (j x) ∈ H := by
      apply inc
      rw [hd]
      change f (B x.val, B 0) = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero]
      exact map_zero f
    let J : LinearMap.ker B →ₗ[ℝ] H :=
      { toFun := fun x => ⟨e (j x), mem x⟩
        map_add' := fun x y => Subtype.ext (by
          change e (j (x.val + y.val)) = e (j x.val) + e (j y.val)
          rw [map_add,map_add])
        map_smul' := fun c x => Subtype.ext (by
          change e (j (c • x.val)) = (c : ℂ) • e (j x.val)
          rw [map_smul,scale]) }
    refine @FiniteDimensional.of_injective ℝ ↥(LinearMap.ker B) _ _ _ ↥H _ _ J ?_
      (FiniteDimensional.trans ℝ ℂ ↥H)
    intro x y he
    exact Subtype.ext (congrArg Prod.fst (e.injective (congrArg (fun w : H => w.val) he)))
  · apply top_unique
    intro x _
    obtain ⟨z,v,hz,hx⟩ := split (e (x,0))
    obtain ⟨a,rfl⟩ := e.surjective z
    obtain ⟨b,rfl⟩ := f.surjective v
    rw [hd, ← map_zero f] at hz
    rw [ht, ← map_add] at hx
    exact Submodule.mem_sup.mpr ⟨a.1, LinearMap.mem_ker.mpr (congrArg Prod.fst (f.injective hz)),
      L b.1, ⟨b.1,rfl⟩, congrArg Prod.fst (e.injective hx).symm⟩

theorem twoTermHodge : Spec.twoTermHodgeType := by
  intro M hM E F ρ ν h k D T ell adj X Y _ _ _ _ B L e f se sf _ _ hd ht
  let C := pairComplex D
  let A : C.Adjoints := pairAdj adj
  obtain ⟨fin₀,dec₀⟩ := smoothDegree hM C (pairEll ell) A ν 0
  obtain ⟨fin₁,dec₁⟩ := smoothDegree hM C (pairEll ell) A ν 1
  have left := realDegree B L e f se D.act T.act hd ht (C.harmonic A 0) fin₀
  have right := realDegree L B f e sf T.act D.act ht hd (C.harmonic A 1) fin₁
  have l := left (by
    intro z hz
    change (0 : E.sections) + T.act (D.act z) = 0
    rw [hz, map_zero, add_zero]) (by
    intro w
    obtain ⟨z,u,v,hz,_,hw⟩ := dec₀ w
    refine ⟨z,v,hz,?_⟩
    change w = (show E.sections from z) + (0 : E.sections) + T.act v at hw
    rwa [add_zero] at hw)
  have r := right (by
    intro z hz
    change D.act (T.act z) + (0 : F.sections) = 0
    rw [hz, map_zero, add_zero]) (by
    intro w
    obtain ⟨z,u,v,_,hz,hw⟩ := dec₁ w
    refine ⟨z,u,hz,?_⟩
    change w = (show F.sections from z) + D.act u + (0 : F.sections) at hw
    rwa [add_zero] at hw)
  exact ⟨l.1,r.1,l.2,r.2⟩

end IndexGeometry.GEO12.ASD
