import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial

/-! Public interfaces for EQ01 Chapter 1. The definitions are shared with later Specs. -/
noncomputable section
namespace FourVolumes.EQ01.Symbols

abbrev Index : Spec.IndexType := @Spec.Index
abbrev Jet : Spec.JetType := @Spec.Jet
abbrev jet : Spec.jetType := @Spec.jet
abbrev project : Spec.projectType := @Spec.project
abbrev top : Spec.topType := @Spec.top
abbrev Expression : Spec.ExpressionType := @Spec.Expression
abbrev jetBox : Spec.jetBoxType := @Spec.jetBox
abbrev FactorsThrough : Spec.FactorsThroughType := @Spec.FactorsThrough
abbrev HasOrder : Spec.HasOrderType := @Spec.HasOrder
abbrev TopAffects : Spec.TopAffectsType := @Spec.TopAffects
abbrev AffineInTop : Spec.AffineInTopType := @Spec.AffineInTop
abbrev FullyNonlinear : Spec.FullyNonlinearType := @Spec.FullyNonlinear
abbrev Quasilinear : Spec.QuasilinearType := @Spec.Quasilinear
abbrev Semilinear : Spec.SemilinearType := @Spec.Semilinear
abbrev AffineLowerTerm : Spec.AffineLowerTermType := @Spec.AffineLowerTerm
abbrev ZeroForcing : Spec.ZeroForcingType := @Spec.ZeroForcing
abbrev multiFactorial : Spec.multiFactorialType := @Spec.multiFactorial
abbrev Coefficients : Spec.CoefficientsType := @Spec.Coefficients
abbrev LinearEquation : Spec.LinearEquationType := @Spec.LinearEquation
abbrev Homogeneous : Spec.HomogeneousType := @Spec.Homogeneous
abbrev action : Spec.actionType := @Spec.action
abbrev frequencyPower : Spec.frequencyPowerType := @Spec.frequencyPower
abbrev complexify : Spec.complexifyType := @Spec.complexify
abbrev fullSymbol : Spec.fullSymbolType := @Spec.fullSymbol
abbrev degreeSymbol : Spec.degreeSymbolType := @Spec.degreeSymbol
abbrev principalSymbol : Spec.principalSymbolType := @Spec.principalSymbol
abbrev Noncharacteristic : Spec.NoncharacteristicType := @Spec.Noncharacteristic
abbrev RegularLevelAt : Spec.RegularLevelAtType := @Spec.RegularLevelAt
abbrev NoncharacteristicLevel : Spec.NoncharacteristicLevelType := @Spec.NoncharacteristicLevel
abbrev IntrinsicNoncharacteristic : Spec.IntrinsicNoncharacteristicType := @Spec.IntrinsicNoncharacteristic
abbrev EllipticAt : Spec.EllipticAtType := @Spec.EllipticAt
abbrev EllipticOn : Spec.EllipticOnType := @Spec.EllipticOn
abbrev characteristicValue : Spec.characteristicValueType := @Spec.characteristicValue
abbrev StrictlyHyperbolic : Spec.StrictlyHyperbolicType := @Spec.StrictlyHyperbolic

end FourVolumes.EQ01.Symbols
