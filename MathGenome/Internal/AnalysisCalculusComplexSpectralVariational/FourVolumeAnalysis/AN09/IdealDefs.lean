import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

noncomputable section
open scoped ENNReal
universe u v
namespace FourVolumeAnalysis.AN09

def singularSeq : Specs.singularSeqType.{u,v} := @Specs.singularSeqValue.{u,v}

def MemSchatten : Specs.MemSchattenType.{u,v} := @Specs.MemSchattenValue.{u,v}

def schattenNorm : Specs.schattenNormType.{u,v} := @Specs.schattenNormValue.{u,v}

def singularPowerSum : Specs.singularPowerSumType.{u,v} := @Specs.singularPowerSumValue.{u,v}

def schattenENorm : Specs.schattenENormType.{u,v} := @Specs.schattenENormValue.{u,v}

def MemSchattenInfty : Specs.MemSchattenInftyType.{u,v} := @Specs.MemSchattenInftyValue.{u,v}

def schattenInftyNorm : Specs.schattenInftyNormType.{u,v} := @Specs.schattenInftyNormValue.{u,v}

def MemCompactInfty : Specs.MemCompactInftyType.{u,v} := @Specs.MemCompactInftyValue.{u,v}

def idealTrace : Specs.idealTraceType.{u} := @Specs.idealTraceValue.{u}

end FourVolumeAnalysis.AN09
