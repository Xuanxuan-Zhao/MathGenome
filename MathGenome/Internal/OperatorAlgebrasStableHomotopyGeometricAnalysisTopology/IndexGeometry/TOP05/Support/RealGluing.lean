import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingExact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingFixed

namespace IndexGeometry.TOP05.RealGluing
universe u

theorem complement : RealGluingSpec.complementType.{u} := complementCore.{u}

theorem homotopy : RealGluingSpec.homotopyType.{u} := homotopyCore.{u}

theorem extension : RealGluingSpec.extensionType.{u} := extensionCore.{u}

theorem gluing : RealGluingSpec.gluingType.{u} := gluingCore.{u}

theorem «exact» : RealGluingSpec.exactType.{u} := exactCore.{u}

theorem product : RealGluingSpec.productType.{u} := productCore.{u}

theorem fixed : RealGluingSpec.fixedType.{u} := fixedCore.{u}

end IndexGeometry.TOP05.RealGluing
