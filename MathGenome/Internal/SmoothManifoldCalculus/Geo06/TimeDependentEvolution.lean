import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TimeDependentEvolution
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Evolution

namespace Geo06.TimeDependentEvolution

open Specs.Geo06.TimeDependentEvolution

universe u

theorem maximal_family_exists : maximal_family_existsType.{u} :=
  SmoothManifolds.Evolution.maximal_family_exists

theorem maximal_unique : maximal_uniqueType.{u} :=
  SmoothManifolds.Evolution.maximal_unique

theorem domain_open_smooth : domain_open_smoothType.{u} :=
  SmoothManifolds.Evolution.domain_open_smooth

theorem restart : restartType.{u} :=
  SmoothManifolds.Evolution.restart

theorem time_diffeomorph : time_diffeomorphType.{u} :=
  SmoothManifolds.Evolution.time_diffeomorph

theorem evolution_exists : evolution_existsType.{u} :=
  SmoothManifolds.Evolution.evolution_exists

theorem evolution_exists_on_boundaryless : evolution_exists_on_boundarylessType.{u} := by
  intro n a M _ S hS
  obtain ⟨E, hSE, hES⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold S hS
  exact ⟨E, hSE, hES, Geo06.TangentBundleStructure.exists_bundle E, evolution_exists E⟩

end Geo06.TimeDependentEvolution
