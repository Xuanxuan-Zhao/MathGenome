import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cubes
import Mathlib.Topology.Algebra.Field

noncomputable section
namespace JointFoundations.FND08
universe w

abbrev LittleCubes := Specs.JointFoundations.FND08.LittleCubes.{w}
abbrev CubeConfigurations := Specs.JointFoundations.FND08.CubeConfigurations.{w}
abbrev affineCoord := Specs.JointFoundations.FND08.affineCoord
abbrev boxInterior {n : ℕ} := @Specs.JointFoundations.FND08.boxInterior n

variable {n : ℕ} {I J K : Type w} [Finite I] [Finite J] [Finite K]

abbrev cubeMap (b : LittleCubes n I) := Specs.JointFoundations.FND08.cubeMap b
abbrev cubeCenters (b : LittleCubes n I) := Specs.JointFoundations.FND08.cubeCenters b
abbrev cubeReindex (e : J ≃ I) (b : LittleCubes n I) :=
  Specs.JointFoundations.FND08.cubeReindex e b
abbrev configReindex (e : J ≃ I) (c : CubeConfigurations n I) :=
  Specs.JointFoundations.FND08.configReindex e c

theorem affineCoord_strictMono {p : ℝ × ℝ} (h : p.1 < p.2) : StrictMono (affineCoord p) :=
  fun _ _ ht => add_lt_add_right (mul_lt_mul_of_pos_left ht (sub_pos.mpr h)) _

theorem cubeMap_isEmbedding (b : LittleCubes n I) (i : I) :
    Topology.IsEmbedding (cubeMap b i) := by
  have hc : Continuous (cubeMap b i) := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply j)))
  apply (hc.isClosedEmbedding _).isEmbedding
  intro x y h
  funext j
  apply Subtype.ext
  apply (affineCoord_strictMono (b.property.1 i j).2.1).injective
  exact congrArg Subtype.val (congrFun h j)

theorem continuous_cubeCenters : Continuous (cubeCenters (n := n) (I := I)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : Continuous (fun b : LittleCubes n I => b.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (hc.fst.add hc.snd).div_const 2

theorem continuous_cubeReindex (e : J ≃ I) :
    Continuous (cubeReindex (n := n) e) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (continuous_apply (e j)).comp continuous_subtype_val

theorem continuous_configReindex (e : J ≃ I) :
    Continuous (configReindex (n := n) e) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (continuous_apply (e j)).comp continuous_subtype_val

theorem cubeReindex_refl (b : LittleCubes n I) : cubeReindex (Equiv.refl I) b = b := rfl
theorem configReindex_refl (c : CubeConfigurations n I) :
    configReindex (Equiv.refl I) c = c := rfl

theorem cubeReindex_trans (e : J ≃ I) (d : K ≃ J) (b : LittleCubes n I) :
    cubeReindex d (cubeReindex e b) = cubeReindex (d.trans e) b := rfl

theorem configReindex_trans (e : J ≃ I) (d : K ≃ J) (c : CubeConfigurations n I) :
    configReindex d (configReindex e c) = configReindex (d.trans e) c := rfl

theorem cubeCenters_reindex (e : J ≃ I) (b : LittleCubes n I) :
    cubeCenters (cubeReindex e b) = configReindex e (cubeCenters b) := rfl

end JointFoundations.FND08
