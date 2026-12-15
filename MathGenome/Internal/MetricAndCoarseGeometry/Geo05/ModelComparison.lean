import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitGeneral
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseInverse
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseComposition

namespace Geo05

/-- Geodesic spaces with isometric actions of the same group are
quasi-isometric if both actions have a net orbit with finite bounded
displacement sets at its basepoint. -/
theorem exists_quasiIsometry_of_orbitHypotheses
    {G X Y : Type*} [Group G] [MetricSpace X] [MetricSpace Y]
    [MulAction G X] [IsIsometricSMul G X]
    [MulAction G Y] [IsIsometricSMul G Y]
    (oX : X) (oY : Y) (hX : Geodesic X) (hY : Geodesic Y)
    (hOrbitX : HasOrbitHypotheses G oX) (hOrbitY : HasOrbitHypotheses G oY) :
    ∃ f : X → Y, IsQuasiIsometry f := by
  obtain ⟨hFiniteX, RX, hNetX⟩ := hOrbitX
  obtain ⟨hFiniteY, RY, hNetY⟩ := hOrbitY
  obtain ⟨hFG, hOrbitMapX⟩ := OrbitGeneral.orbitQuasiIsometry oX RX hX hNetX hFiniteX
  have hOrbitMapY := (OrbitGeneral.orbitQuasiIsometry oY RY hY hNetY hFiniteY).2
  obtain ⟨S, hS, hSFinite⟩ := Group.fg_iff.mp hFG
  let : NormedGroup G := wordNormedGroup hS
  let : Nonempty X := ⟨oX⟩
  let : Nonempty Y := ⟨oY⟩
  have hfX : IsQuasiIsometry (fun g : G => g • oX) := hOrbitMapX oX hSFinite hS
  have hfY : IsQuasiIsometry (fun g : G => g • oY) := hOrbitMapY oY hSFinite hS
  obtain ⟨lam, ε, hEmbedding⟩ := hfX.1
  obtain ⟨D, hDense⟩ := isCoarselySurjective_iff.mp hfX.2
  obtain ⟨inverse, hInverse, _⟩ := exists_quasiInverse hEmbedding hDense
  exact ⟨(fun g : G => g • oY) ∘ inverse, IsQuasiIsometry.comp hfY hInverse⟩

end Geo05
