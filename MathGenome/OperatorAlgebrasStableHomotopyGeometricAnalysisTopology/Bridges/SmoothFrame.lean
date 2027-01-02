import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_4
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
namespace IndexGeometry.TOP08.Framed
open scoped Manifold ContDiff Topology
open JointTopology.HandleData
variable {M : Geometry.Space} {p q : ℕ} (A : Datum M p q)

private theorem disk_neighborhood (x : Surgery.S p) :
    Surgery.cut p q ∈ 𝓝 (x, (0 : V (q+1))) := by
  have hc : Continuous (fun z : Surgery.S p × V (q+1) => ‖z.2‖) := continuous_snd.norm
  exact Filter.mem_of_superset
    ((isOpen_lt hc (continuous_const (y := (1:ℝ)))).mem_nhds (by simp))
    (fun _ hz => show _ ≤ (1:ℝ) from le_of_lt hz)

/-- A constant vector of the disk factor along the zero section is smooth.
Only the disk factor is globally trivialized here. -/
theorem verticalSmooth (v : V (q+1)) :
    ContMDiff 𝓘(ℝ,V p) ((Surgery.model p q).prod 𝓘(ℝ,V p × V (q+1))) ∞
      (fun x : Surgery.S p =>
        (⟨(x,0), (0,v)⟩ : TangentBundle (Surgery.model p q) (Surgery.S p × V (q+1)))) := by
  let z := fun x : Surgery.S p =>
    (⟨x,0⟩ : TangentBundle 𝓘(ℝ,V p) (Surgery.S p))
  have hz : ContMDiff 𝓘(ℝ,V p) ((𝓘(ℝ,V p)).prod 𝓘(ℝ,V p)) ∞ z := by
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,V p) : Surgery.S p → Type)
  let w : TangentBundle 𝓘(ℝ,V (q+1)) (V (q+1)) := ⟨0,v⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞)
    (I := 𝓘(ℝ,V p)) (I' := 𝓘(ℝ,V (q+1))) (M := Surgery.S p) (M' := V (q+1))).comp
    (hz.prodMk (contMDiff_const (c := w)))

/-- Smooth lifts of the normal basis in the ambient tangent bundle. The
derivative within the disk agrees with the derivative at its center. -/
theorem regularFrame (v : V (q+1)) :
    ContMDiff 𝓘(ℝ,V p) (M.model.prod 𝓘(ℝ,Fin M.dim → ℝ)) ∞
      (fun x => (⟨core A x, Surgery.splitting A x (0,v)⟩ : TangentBundle M.model M)) := by
  let f := Surgery.extend (M := M) A.a
  let W := fun x : Surgery.S p =>
    (⟨(x,0), (0,v)⟩ : TangentBundle (Surgery.model p q) (Surgery.S p × V (q+1)))
  have he : (fun x => (⟨core A x, Surgery.splitting A x (0,v)⟩ : TangentBundle M.model M)) =
      tangentMap (Surgery.model p q) M.model f ∘ W := by
    funext y
    have base : core A y = f (y,0) := by
      simp [f, Surgery.extend, core, Surgery.core, Surgery.center]
    change (⟨core A y, mfderivWithin (Surgery.model p q) M.model f (Surgery.cut p q)
      (y,0) (0,v)⟩ : TangentBundle M.model M) =
      ⟨f (y,0), mfderiv (Surgery.model p q) M.model f (y,0) (0,v)⟩
    rw [mfderivWithin_of_mem_nhds (disk_neighborhood y),base]
  rw [he]
  intro x
  exact ((A.smooth.contMDiffAt (disk_neighborhood x)).contMDiffAt_tangentMap
    (X := W x) (m := ∞) (by simp)).comp x (verticalSmooth v x)

/-- In the intrinsic normal quotient the projected columns are a basis in
each fiber, and the columns before projection have smooth lifts. -/
theorem smoothNormalFrame :
    (∀ x, Function.Bijective (diskDerivative A x)) ∧
    ∀ v : V (q+1), ContMDiff 𝓘(ℝ,V p) (M.model.prod 𝓘(ℝ,Fin M.dim → ℝ)) ∞
      (fun x => (⟨core A x, Surgery.splitting A x (0,v)⟩ : TangentBundle M.model M)) :=
  ⟨normalFrame A, regularFrame A⟩


open Surgery.Framed

/-- The derivative in the disk direction, before passage to the quotient. -/
def verticalLift (x : Surgery.S p) :
    V (q+1) →ₗ[ℝ] GEO12.Tangent M (core A x) :=
  (Surgery.splitting A x).toLinearMap.comp (LinearMap.inr ℝ _ _)

theorem coreSmooth : ContMDiff 𝓘(ℝ,V p) M.model ∞ (core A) := by
  let f := Surgery.extend (M := M) A.a
  have eq : core A = f ∘ (fun y : Surgery.S p => (y,(0 : V (q+1)))) := by
    funext y
    simp [f, Surgery.extend, core, Surgery.core, Surgery.center]
  rw [eq]
  intro x
  exact (A.smooth.contMDiffAt (disk_neighborhood x)).comp x
    (contMDiffAt_id.prodMk contMDiffAt_const)

/-- The columns complement the derivative of the actual core. -/
def derivativeFrame : BasedFrame M p q where
  dim := A.dim
  i := core A
  inside := by
    rintro _ ⟨x,rfl⟩
    exact A.inside ⟨(x, Surgery.center q), rfl⟩
  emb := A.embedding.comp (isEmbedding_prodMkLeft (Surgery.center q))
  smooth := coreSmooth A
  lift := verticalLift A
  regular := regularFrame A
  full := by
    intro x
    have eq : (fun z : V p × V (q+1) =>
        mfderiv 𝓘(ℝ,V p) M.model (core A) x z.1 + verticalLift A x z.2) =
        (Surgery.splitting A x : _ → _) := by
      funext z
      rw [coreDerivative]
      change Surgery.splitting A x (z.1,0) + Surgery.splitting A x (0,z.2) = _
      rw [← map_add]
      simp
    rw [eq]
    exact (Surgery.splitting A x).bijective

/-- A genuine smooth frame for every datum, with prescribed disk derivative
in the tangent quotient, without rescaling or a choice of stable framing. -/
def smoothFrameStatement : Prop :=
  ∀ {N : Geometry.Space} {r s : ℕ} (B : Surgery.Datum N r s),
    (∀ x, Function.Bijective (Surgery.diskDerivative B x)) ∧
    ∃ C : BasedFrame N r s, realizes C B 1

theorem smoothFrameRealization : smoothFrameStatement := by
  intro N r s B
  refine ⟨normalFrame B, derivativeFrame B, rfl, ?_⟩
  intro x v
  rw [one_smul]
  rfl

end IndexGeometry.TOP08.Framed
