import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

namespace YeChenII

@[inherit_doc LimitSpec.FreeUltrafilter]
abbrev FreeUltrafilter := LimitSpec.FreeUltrafilter

abbrev freeFilter := LimitSpec.freeFilter

abbrev ordinaryFilter := LimitSpec.ordinaryFilter

@[inherit_doc LimitSpec.jointFilter]
abbrev jointFilter := @LimitSpec.jointFilter

@[inherit_doc LimitSpec.InnerTendsto]
abbrev InnerTendsto := @LimitSpec.InnerTendsto

@[inherit_doc LimitSpec.IteratedTendsto]
abbrev IteratedTendsto := @LimitSpec.IteratedTendsto

@[inherit_doc LimitSpec.ScaleIsLittleO]
abbrev ScaleIsLittleO := @LimitSpec.ScaleIsLittleO

@[inherit_doc LimitSpec.ScaleIsBigO]
abbrev ScaleIsBigO := @LimitSpec.ScaleIsBigO

@[inherit_doc LimitSpec.ScalesComparable]
abbrev ScalesComparable := @LimitSpec.ScalesComparable

@[inherit_doc LimitSpec.EventuallyContainsCompacts]
abbrev EventuallyContainsCompacts := @LimitSpec.EventuallyContainsCompacts

@[inherit_doc LimitSpec.TendstoLocallyUniformlyOn]
abbrev TendstoLocallyUniformlyOn := @LimitSpec.TendstoLocallyUniformlyOn

@[inherit_doc LimitSpec.compDomain]
abbrev compDomain := @LimitSpec.compDomain

@[inherit_doc LimitSpec.chartInverseDomain]
abbrev chartInverseDomain := @LimitSpec.chartInverseDomain

@[inherit_doc LimitSpec.chartInverse]
noncomputable abbrev chartInverse := @LimitSpec.chartInverse

end YeChenII
