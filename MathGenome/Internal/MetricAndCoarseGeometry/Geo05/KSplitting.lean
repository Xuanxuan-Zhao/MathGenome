import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerSide
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAffineBusemann
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KParallelLines
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLineLaw
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProductMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSplitting

set_option autoImplicit false

namespace Geo05

open KLineLaw ProductMetric
open SplittingSpec (zeroLevel)

universe u

private theorem geodesic_of_geodesicConvex {X : Type u} [MetricSpace X]
    (hgeo : Geodesic X) {Y : Set X} (hconv : GeodesicConvex Y) : Geodesic Y := by
  apply geodesic_iff_normalized.mpr
  intro x y
  obtain ⟨p⟩ := geodesic_iff_normalized.mp hgeo (x : X) (y : X)
  let q : Path x y :=
    { toFun := fun t => ⟨p.val t, hconv x.property y.property p t⟩
      continuous_toFun := p.val.continuous.subtype_mk _
      source' := Subtype.ext p.val.source
      target' := Subtype.ext p.val.target }
  exact ⟨⟨q, fun s t => p.property s t⟩⟩

private theorem cbb_zero_subtype {X : Type u} [MetricSpace X]
    (h : CBB 0 X) (Y : Set X) : CBB 0 Y := by
  intro p x y z _ _ _ _ hxy hyz hzx
  exact h p.val x.val y.val z.val trivial trivial trivial trivial hxy hyz hzx

/-- Splitting along a given line, with the Busemann function as the real coordinate. -/
theorem lineSplitting : SplittingSpec.lineSplitting := by
  intro X _ _ hgeo hcbb γ
  let Y := zeroLevel γ
  have hrev := reverseSquaredDistanceComparison_of_cbb_zero hcbb
  have hb := lipschitz_busemann_plus γ
  have hclosed : IsClosed Y := isClosed_eq hb.continuous continuous_const
  have hconv : GeodesicConvex Y := by
    intro x y hx hy p t
    change busemannPlus γ x = 0 at hx
    change busemannPlus γ y = 0 at hy
    change busemannPlus γ (p.val t) = 0
    rw [busemann_plus_affine hrev γ p t, hx, hy, mul_zero, mul_zero, add_zero]
  refine ⟨hclosed, hconv, ProperSpace.of_isClosed hclosed,
    geodesic_of_geodesicConvex hgeo hconv, cbb_zero_subtype hcbb Y, ?_⟩
  choose α hα using exists_prescribed_busemann_line hgeo γ (busemann_plus_affine hrev γ)
  have hshift (x : X) (s t : ℝ) : (α ((α x).val s)).val t = (α x).val (s + t) := by
    obtain ⟨β, hβ, heval⟩ := exists_shifted_line (hα x) s
    rw [line_unique hrev hb (hα ((α x).val s)) hβ, heval]
  have hzero (y : Y) : busemannPlus γ y.val = 0 := y.property
  let f (p : BinaryProduct Y ℝ) : X := (α (first p).val).val (second p)
  have hf : Isometry f := Isometry.of_dist_eq <| by
    intro p q
    let x := first p
    let y := first q
    let t := second p
    let s := second q
    have hy := dist_sq_along_line hrev hb (hα y.val) x.val s
    rw [hzero x, hzero y] at hy
    have hx := dist_sq_along_line hrev hb (hα x.val) ((α y.val).val s) t
    rw [(hα y.val).2 s, hzero x, hzero y, dist_comm ((α y.val).val s) x.val] at hx
    have hdist : dist (f p) (f q) ^ 2 = dist x y ^ 2 + (t - s) ^ 2 := by
      change dist ((α x.val).val t) ((α y.val).val s) ^ 2 = _
      rw [dist_comm ((α x.val).val t), hx, hy]
      change _ = dist x.val y.val ^ 2 + _
      ring
    rw [binaryDist]
    change dist (f p) (f q) = Real.sqrt (dist x y ^ 2 + dist t s ^ 2)
    rw [Real.dist_eq, sq_abs, ← hdist, Real.sqrt_sq dist_nonneg]
  have hsurj : Function.Surjective f := by
    intro x
    let r := busemannPlus γ x
    let y : Y := ⟨(α x).val (-r), by
      change busemannPlus γ ((α x).val (-r)) = 0
      rw [(hα x).2 (-r), add_neg_cancel]⟩
    refine ⟨binaryPoint y r, ?_⟩
    change (α ((α x).val (-r))).val r = x
    rw [hshift, neg_add_cancel, (hα x).1]
  let e : BinaryProduct Y ℝ ≃ᵢ X :=
    ⟨Equiv.ofBijective f ⟨hf.injective, hsurj⟩, hf⟩
  have hγ : PrescribedBusemannIncrease (busemannPlus γ) (γ.val 0) γ := by
    refine ⟨rfl, fun t => ?_⟩
    rw [busemann_plus_on_line γ t, busemann_plus_on_line γ 0, zero_add]
  let o : Y := ⟨γ.val 0, busemann_plus_on_line γ 0⟩
  refine ⟨o, e, rfl, ?_, ?_, ?_⟩
  · intro t
    change (α (γ.val 0)).val t = γ.val t
    rw [line_unique hrev hb (hα (γ.val 0)) hγ]
  · intro y
    exact (hα y.val).1
  · intro y t
    change busemannPlus γ ((α y.val).val t) = t
    rw [(hα y.val).2 t, hzero y, zero_add]

end Geo05
