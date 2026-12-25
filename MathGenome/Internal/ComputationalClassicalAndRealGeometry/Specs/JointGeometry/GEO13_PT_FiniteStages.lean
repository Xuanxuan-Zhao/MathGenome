import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT

/-! Finite-stage geometry for the transverse inverse-image construction. -/

namespace JointGeometry.PT.Specs.FiniteStages

open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open SmoothManifolds.ModelData (Euclidean)
open Set Topology
open scoped unitInterval ContDiff Matrix.Norms.Elementwise

noncomputable section

private theorem continuous_finite_coordinates (n N : ℕ) :
    Continuous (coordinates : FiniteThom n (Fin N) → ThomCoordinates N) := by
  apply continuous_quot_lift
  apply continuous_const.sumElim
  have hp : Continuous (fun d : Disk n (Fin N) => d.val.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hv : Continuous (fun d : Disk n (Fin N) => d.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ha : Continuous (fun d : Disk n (Fin N) => 1 - squaredLength d.val.val.2) := by
    unfold squaredLength
    fun_prop
  exact ha.prodMk ((ha.smul hp).prodMk (ha.smul hv))

private theorem normalDerivative_range {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier) :
    ∃ p : Disk n (Fin F.ambientDim), p.val.val.2 = 0 ∧
      F.loop (toCube x.val) = diskClass onSphere p ∧
      LinearMap.range (normalDerivative F.loop x.val).toLinearMap = plane p.val.val.1 := by
  obtain ⟨V, hV, hsub, hbase, hsm, hr⟩ := F.transverse
  -- Check the order in the shared transverse-lift predicate at elaboration.
  change ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap F.loop) V at hsm
  exact hr x.val (F.carrier_eq ▸ x.property)

/-- The classifying plane of a transverse zero is obtained by reading
its projector coordinate. Compactness of the chosen finite stage is
not needed for continuity along the zero set. -/
noncomputable def transverseClassifying {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) : C(F.preimage.carrier, Grassmannian n F.ambientDim) := by
  let P (x : F.preimage.carrier) := ((normalDerivative_range F x).choose).val.val.1
  have hP (x : F.preimage.carrier) :
      (P x).val = (coordinateMap F.loop x.val).2.1 := by
    obtain ⟨h₀, hdisc, _⟩ := (normalDerivative_range F x).choose_spec
    change (P x).val = (coordinates (F.loop (toCube x.val))).2.1
    rw [hdisc]
    change (P x).val = (1 - squaredLength ((normalDerivative_range F x).choose).val.val.2) •
      (P x).val
    simp [h₀, squaredLength]
  refine ⟨P, ?_⟩
  apply Continuous.subtype_mk
  have hToCube : Continuous (toCube (q := d + n)) := continuous_pi fun i =>
    continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const _)
  have h : Continuous (fun x : F.preimage.carrier => (coordinateMap F.loop x.val).2.1) :=
    ((continuous_finite_coordinates n F.ambientDim).comp
    (F.loop.val.continuous.comp (hToCube.comp continuous_subtype_val))).snd.fst
  exact h.congr fun x => (hP x).symm

namespace Expected

def transverseClassifying : Type :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)} (F : TransverseLift f),
    C(F.preimage.carrier, Grassmannian n F.ambientDim)

def exists_finite_lift : Prop :=
  ∀ {q n : ℕ} (f : CubicalLoop q (thomStage n)),
    ∃ (N : ℕ) (g : CubicalLoop q (finiteThomStage n N)),
      ∀ x, finiteToUniversalThom n N (g x) = f x

def exists_finite_homotopy_lift : Prop :=
  ∀ {q n : ℕ} {f g : CubicalLoop q (thomStage n)}
    (_h : GenLoop.Homotopic f g),
    ∃ (N : ℕ) (u v : CubicalLoop q (finiteThomStage n N)),
      GenLoop.Homotopic u v ∧
      (∀ x, finiteToUniversalThom n N (u x) = f x) ∧
      (∀ x, finiteToUniversalThom n N (v x) = g x)

def toCube_cubePoint : Prop :=
  ∀ {q : ℕ} (x : Fin q → I),
    toCube (cubePoint 1 x) = x

def diskClass_mem_zeroSection_iff : Prop :=
  ∀ {n N : ℕ} (p : Disk n (Fin N)),
    diskClass onSphere p ∈ zeroSection n N ↔ p.val.val.2 = 0

def squaredLength_eq_zero_iff : Prop :=
  ∀ {ι : Type} [Fintype ι] (v : ι → ℝ),
    squaredLength v = 0 ↔ v = 0

def stabilized_disk_mem_zeroSection_iff : Prop :=
  ∀ {n N : ℕ} (t : I) (p : Disk n (Fin N)),
    stabilizeThom n N (diskClass _ (lineParameter t, p)) ∈ zeroSection (n + 1) (1 + N) ↔
      (t : ℝ) = 1 / 2 ∧ diskClass onSphere p ∈ zeroSection n N

def finite_suspension_lift : Prop :=
  ∀ {q n N : ℕ} (maps : StructureMaps)
    (_hm : UsesLineStabilization maps) {f : CubicalLoop q (thomStage n)}
    (u : CubicalLoop q (finiteThomStage n N))
    (_hu : ∀ x, finiteToUniversalThom n N (u x) = f x),
    ∃ v : CubicalLoop (q + 1) (finiteThomStage (n + 1) (1 + N)),
      (∀ x, finiteToUniversalThom (n + 1) (1 + N) (v x) =
        mapLoop (maps n) (suspendLoop f) x) ∧
      ∀ x, v x ∈ zeroSection (n + 1) (1 + N) ↔
        (x (Fin.last q) : ℝ) = 1 / 2 ∧ u (Fin.init x) ∈ zeroSection n N

/-- The derivative test for smooth finite-stage representatives. -/
def normalDerivative_range_le_smooth : Prop :=
  ∀ {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) (p : Disk n (Fin N))
    (_hf : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateMap f) x)
    (_hp : f (toCube x) = diskClass onSphere p) (_h₀ : p.val.val.2 = 0),
    LinearMap.range (normalDerivative f x).toLinearMap ≤ plane p.val.val.1

/-- Analytic special case retained for existing callers. -/
def normalDerivative_range_le : Prop :=
  ∀ {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) (p : Disk n (Fin N))
    (_hf : ContDiffAt ℝ ω (coordinateMap f) x)
    (_hp : f (toCube x) = diskClass onSphere p) (_h₀ : p.val.val.2 = 0),
    LinearMap.range (normalDerivative f x).toLinearMap ≤ plane p.val.val.1

def transverseClassifying_at_zero : Prop :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier),
    ∃ p : Disk n (Fin F.ambientDim), p.val.val.2 = 0 ∧ p.val.val.1 = FiniteStages.transverseClassifying F x ∧
      F.loop (toCube x.val) = diskClass onSphere p

def continuous_normalDerivative : Prop :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f),
    Continuous (fun x : F.preimage.carrier => normalDerivative F.loop x.val)

def normalDerivative_fiber_equiv : Prop :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier),
    ∃ e : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x ≃ₗ[ℝ]
        plane (FiniteStages.transverseClassifying F x),
      ∀ v, (e v).val = normalDerivative F.loop x.val v.val

def exists_nonboundary_disk : Prop :=
  ∀ {n N : ℕ} {y : FiniteThom n (Fin N)}
    (_hy : y ≠ basepoint onSphere),
    ∃ p : Disk n (Fin N), y = diskClass onSphere p ∧ ¬ onSphere p

def transverse_suspension_lift : Prop :=
  ∀ {d n : ℕ} (maps : StructureMaps)
    (_hm : UsesLineStabilization maps) {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f),
    ∃ (G : TransverseLift (d := d) (n := n + 1) (mapLoop (maps n) (suspendLoop f)))
      (hN : G.ambientDim = 1 + F.ambientDim)
      (e : JointGeometry.Smooth.Diffeomorph F.preimage.manifold G.preimage.manifold),
      IsZeroStabilization F.preimage G.preimage ∧
      ∀ x : F.preimage.carrier,
        (e.toEquiv x).val = Fin.snoc x.val 0 ∧
        (hN ▸ FiniteStages.transverseClassifying G (e.toEquiv x) : Grassmannian (n + 1) (1 + F.ambientDim)) =
          stabilize n F.ambientDim (FiniteStages.transverseClassifying F x)

def isCompact_zeroLocus : Prop :=
  ∀ {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)),
    IsCompact (zeroLocus f)

def zeroLocus_inside_cube : Prop :=
  ∀ {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    {x} (_hx : x ∈ zeroLocus f) (i : Fin q),
    |x i| < 1

def collapse_zero_locus : Prop :=
  ∀ {d n N : ℕ} {E : Embedded d n} {G : GaussMap E}
    {U : Placement E} {A : NormalMap G N} {f : CubicalLoop (d + n) (thomStage n)}
    (_hf : IsCollapse U A f) (x : Fin (d + n) → I),
    f x ∈ finiteToUniversalThom n N '' zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier

def collapse_finite_lift : Prop :=
  ∀ {d n N : ℕ} {E : Embedded d n} {G : GaussMap E}
    {U : Placement E} {A : NormalMap G N} {f : CubicalLoop (d + n) (thomStage n)}
    (_hf : IsCollapse U A f),
    ∃ g : CubicalLoop (d + n) (finiteThomStage n N),
      (∀ x, finiteToUniversalThom n N (g x) = f x) ∧
      (∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier)

def transverseLift_enlarge : Prop :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) {K : ℕ} (_h : F.ambientDim ≤ K),
    ∃ G : TransverseLift f, G.ambientDim = K ∧ G.preimage = F.preimage

def exists_common_finite_homotopy : Prop :=
  ∀ {d n : ℕ} {f g : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : TransverseLift g) (_h : GenLoop.Homotopic f g),
    ∃ (K : ℕ) (F' : TransverseLift f) (G' : TransverseLift g)
      (hF : F'.ambientDim = K) (hG : G'.ambientDim = K),
      F'.preimage = F.preimage ∧ G'.preimage = G.preimage ∧
      GenLoop.Homotopic (hF ▸ F'.loop : CubicalLoop (d + n) (finiteThomStage n K))
        (hG ▸ G'.loop)

def exists_collared_homotopy : Prop :=
  ∀ {q : ℕ} {X : BasedSpace.{0}} {f g : CubicalLoop q X}
    (_h : GenLoop.Homotopic f g),
    ∃ H : f.val.HomotopyRel g.val (Cube.boundary (Fin q)),
      (∀ t : I, (t : ℝ) ≤ 1 / 4 → ∀ x, H (t, x) = f x) ∧
      (∀ t : I, 3 / 4 ≤ (t : ℝ) → ∀ x, H (t, x) = g x)

end Expected

end

end JointGeometry.PT.Specs.FiniteStages
