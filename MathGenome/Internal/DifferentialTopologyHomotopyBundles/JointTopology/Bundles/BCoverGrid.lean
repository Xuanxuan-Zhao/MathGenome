import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoverGrid

noncomputable section
namespace JointTopology.Bundles.Cover
universe u v w z

abbrev patch : BCoverGrid.patch_type.{w} := @BCoverGrid.patch.{w}
abbrev smallFamily : BCoverGrid.smallFamily_type.{w,z} := @BCoverGrid.smallFamily.{w,z}
abbrev relative : BCoverGrid.relative_type.{u,v,w} := @BCoverGrid.relative.{u,v,w}
abbrev restriction : BCoverGrid.restriction_type.{u,v,w} := @BCoverGrid.restriction.{u,v,w}
abbrev coface : BCoverGrid.coface_type.{u,v,w} := @BCoverGrid.coface.{u,v,w}
abbrev C : BCoverGrid.C_type.{u,v,w,z} := @BCoverGrid.C.{u,v,w,z}
abbrev omitIndex : BCoverGrid.omitIndex_type.{u,v,w,z} := @BCoverGrid.omitIndex.{u,v,w,z}
abbrev horizontal : BCoverGrid.horizontal_type.{u,v,w,z} := @BCoverGrid.horizontal.{u,v,w,z}
abbrev differential : BCoverGrid.differential_type.{u,v,w} := @BCoverGrid.differential.{u,v,w}
abbrev vertical : BCoverGrid.vertical_type.{u,v,w,z} := @BCoverGrid.vertical.{u,v,w,z}
abbrev augmentation : BCoverGrid.augmentation_type.{u,v,w,z} := @BCoverGrid.augmentation.{u,v,w,z}
abbrev column : BCoverGrid.column_type.{u,v,w,z} := @BCoverGrid.column.{u,v,w,z}
abbrev columnMap : BCoverGrid.columnMap_type.{u,v,w,z} := @BCoverGrid.columnMap.{u,v,w,z}
abbrev grid : BCoverGrid.grid_type.{u,v,w,z} := @BCoverGrid.grid.{u,v,w,z}
abbrev total : BCoverGrid.total_type.{u,v,w,z} := @BCoverGrid.total.{u,v,w,z}
abbrev degreeRaise : BCoverGrid.degreeRaise_type.{u,v} := @BCoverGrid.degreeRaise.{u,v}
abbrev smallComplex : BCoverGrid.smallComplex_type.{u,v,w,z} := @BCoverGrid.smallComplex.{u,v,w,z}
abbrev augment : BCoverGrid.augment_type.{u,v,w,z} := @BCoverGrid.augment.{u,v,w,z}
abbrev smallToTotal : BCoverGrid.smallToTotal_type.{u,v,w,z} := @BCoverGrid.smallToTotal.{u,v,w,z}

end JointTopology.Bundles.Cover
